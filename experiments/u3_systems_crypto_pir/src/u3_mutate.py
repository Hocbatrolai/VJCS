import sys; sys.dont_write_bytecode = True
r"""U3 adversarial inputs: mutations of certificates and of epoch bundles (threats A3, A4, A5).

Every generator is seeded and yields (family, bytes).  Families:

  certificate, byte level     bitflip, byteset, truncate, insert, overwrite_ff (length overflow)
  certificate, structure      drop_page, dup_page, reorder_pages, foreign_page, page_header (mask, lifted mask,
                              hasOb bits, constraints, algorithm, effect of a disclosed page), decision,
                              ob_mode, ob_strip, ob_drop, ob_add, ob_alter (A5), support_drop, support_add,
                              bag_forged, bag_honest, and with a Merkle key table km_entry, km_proof, km_missing
  bundle                      bitflip, truncate, resign (a changed manifest signed with an attacker key:
                              ob_mode, flags, root mask / lifted mask / hasOb), and the transparency families
                              no_evidence, index, proof_flip, proof_other, one_witness, unknown_witness,
                              foreign_log_key, split_view (a manifest that is not the logged leaf)

A mutant may still be a valid certificate of the same decision (a superfluous page dropped, an
unused bit flipped inside a spare field): the harness accepts that only when the verdict line
equals the honest one.
"""
import random

import u3_crypto as X
import u3_ref as R
import u3_wire as W


class _Ident(dict):
    def __missing__(self, k):
        return k


IDENT = _Ident()
ATTACKER = X.sha256(b'u3-test-key:attacker')


def _flip(b, rng):
    i = rng.randrange(len(b) * 8)
    out = bytearray(b)
    out[i >> 3] ^= 1 << (i & 7)
    return bytes(out)


def byte_mutants(rng, data, n):
    for _ in range(n):
        if not data:
            return
        r = rng.random()
        if r < 0.62:
            yield 'bitflip', _flip(data, rng)
        elif r < 0.72:
            out = bytearray(data)
            out[rng.randrange(len(out))] = rng.randrange(256)
            yield 'byteset', bytes(out)
        elif r < 0.84:
            yield 'truncate', data[:rng.randrange(len(data))]
        elif r < 0.92:
            i = rng.randrange(len(data) + 1)
            yield 'insert', data[:i] + bytes(rng.randrange(256) for _ in range(rng.randint(1, 4))) + data[i:]
        else:
            i, k = rng.randrange(len(data)), rng.randint(1, 5)
            yield 'overwrite_ff', data[:i] + b'\xff' * min(k, len(data) - i) + data[i + k:]


def _forge_page(rng, page):
    """A disclosed page with one field of one header (or the page's own algorithm / effect) changed."""
    j = W.dec_page(page)
    if j['kind'] == 'r' or not j.get('slots'):
        if j['kind'] == 'r':
            j['effect'] = 'D' if j['effect'] == 'P' else 'P'
        else:
            j['alg'] = 'PO' if j['alg'] != 'PO' else 'DO'
        return W.enc_page(j, IDENT)
    s = rng.choice(j['slots'])
    dom = [x for i, x in enumerate(W.STATES) if (W.DOMAIN[j['alg']] >> i) & 1]
    what = rng.choice(['m', 'm', 'ob', 'lm', 'own', 'alg', 'kind'])
    if what == 'm':
        x = rng.choice(dom)
        s['m'] = [y for y in s['m'] if y != x] if x in s['m'] else s['m'] + [x]
    elif what == 'ob':
        s['ob'] = [s['ob'][0] ^ rng.randint(0, 1), s['ob'][1] ^ 1]
    elif what == 'lm' and 'lm' in s:
        x = rng.choice(dom)
        s['lm'] = [y for y in s['lm'] if y != x] if x in s['lm'] else s['lm'] + [x]
    elif what == 'own' and s.get('own'):
        s['own'] = s['own'][1:]
        if not s['own']:
            del s['own']
    elif what == 'alg':
        j['alg'] = rng.choice([a for a in ('DO', 'PO', 'FA', 'DUP', 'PUD') if a != j['alg']])
        for t in j['slots']:
            t['m'] = [y for y in t['m'] if y in W.STATES[:6]] or ['NA']
            if 'lm' in t:
                t['lm'] = [y for y in t['lm'] if y in W.STATES[:6]] or ['NA']
    else:
        s['k'] = rng.choice([k for k in 'rps' if k != s['k']])
    return W.enc_page(j, IDENT)


def cert_mutants(rng, cert, n, attrs=None, parents=None, entries=None, foreign=(), pinned=False):
    """Structure-level mutants of one certificate.  entries: {key index: key entry} of the store
    (to forge bags); foreign: pages of the same store that the certificate does not disclose."""
    c = W.dec_cert(cert)
    base = dict(c)
    for _ in range(n):
        m = dict(base, pages=list(base['pages']), support=list(base['support']), obligations=list(base['obligations']))
        r = rng.random()
        raw = False
        if r < 0.16 and m['pages']:
            m['pages'].pop(rng.randrange(len(m['pages'])))
            fam = 'drop_page'
        elif r < 0.19 and m['pages']:
            m['pages'].append(rng.choice(m['pages']))
            fam, raw = 'dup_page', True
        elif r < 0.22 and len(m['pages']) > 1:
            m['pages'].reverse()
            fam, raw = 'reorder_pages', True
        elif r < 0.27 and foreign:
            m['pages'].append(rng.choice(foreign))
            fam = 'foreign_page'
        elif r < 0.42 and m['pages']:
            i = rng.randrange(len(m['pages']))
            try:
                m['pages'][i] = _forge_page(rng, m['pages'][i])
            except (ValueError, KeyError):
                continue
            fam = 'page_header'
        elif r < 0.54:
            m['decision'] = rng.choice([d for d in W.STATES[:6] if d != m['decision']])
            fam = 'decision'
        elif r < 0.60:
            m['ob_mode'] = rng.choice([x for x in W.OB_MODES if x != m['ob_mode']])
            if m['ob_mode'] is None:
                m['obligations'] = []
            fam = 'ob_mode'
        elif r < 0.74 and m['ob_mode'] is not None:
            obs = m['obligations']
            k = rng.randrange(4)
            if k == 0 and obs:
                m['obligations'], fam = [], 'ob_strip'
            elif k == 1 and obs:
                obs.pop(rng.randrange(len(obs)))
                fam = 'ob_drop'
            elif k == 2 and obs:
                i = rng.randrange(len(obs))
                kind, oid, pairs = obs[i]
                if pairs:
                    p = list(pairs)
                    p[0] = (p[0][0], p[0][1] + 'x')
                    obs[i] = (kind, oid, tuple(p))
                else:
                    obs[i] = (kind, oid + 'x', pairs)
                fam = 'ob_alter'
            else:
                m['obligations'] = sorted(obs + [('O', 'zz-forged', ())])
                fam = 'ob_add'
        elif r < 0.80 and m['support']:
            m['support'].pop(rng.randrange(len(m['support'])))
            fam = 'support_drop'
        elif r < 0.84 and entries:
            have = {i for i, _, _ in m['support']}
            spare = [i for i in entries if i not in have]
            if not spare:
                continue
            m['support'].append((rng.choice(spare), None, None))
            fam = 'support_add'
        elif r < 0.97 and m['support'] and entries is not None:
            i = rng.randrange(len(m['support']))
            idx, proof, _ = m['support'][i]
            en = proof[0] if proof is not None else entries.get(idx)
            if en is None:
                continue
            try:
                bag = R.derive(en, attrs, parents)
            except R.Unsupported:
                continue
            if rng.random() < 0.15:
                m['support'][i], fam = (idx, proof, bag), 'bag_honest'
            else:
                k = rng.randrange(3)
                forged = bag[1:] if (k == 0 and bag) else (bag + ['zz-forged'] if k == 1 else ['1' if bag == ['0'] else '0'])
                if R.bag_key(forged) == R.bag_key(bag):
                    forged = bag + ['zz-forged']
                m['support'][i], fam = (idx, proof, forged), 'bag_forged'
        else:
            kms = [i for i, (_, proof, _) in enumerate(m['support']) if proof is not None]
            if not kms:
                continue
            i = rng.choice(kms)
            idx, (en, path), bag = m['support'][i]
            k = rng.randrange(3)
            if k == 0:
                others = [e2 for j2, (_, p2, _) in enumerate(m['support']) if p2 is not None and j2 != i for e2 in [p2[0]]]
                m['support'][i] = (idx, (others[0] if others else (W.K_RAW, 'zz-forged'), path), bag)
                fam = 'km_entry'
            elif k == 1 and path:
                p2 = list(path)
                p2[rng.randrange(len(p2))] = _flip(p2[0], rng)
                m['support'][i], fam = (idx, (en, p2), bag), 'km_proof'
            else:
                m['support'][i], fam = (idx, None, bag), 'km_missing'
        try:
            yield fam, W.enc_cert(m, raw=raw)
        except (ValueError, KeyError):
            continue


def resign(manifest_bytes, change, seed=ATTACKER):
    """A manifest changed by `change(decoded manifest)` and signed with another key."""
    m = W.dec_manifest(manifest_bytes)
    change(m)
    man = W.enc_manifest(m)
    return man, X.ed_sign(seed, W.SIGN_CONTEXT + man)


def _root_mask(m):
    m['root']['m'] = [x for x in W.STATES[:6] if x not in m['root']['m']] or ['P']


def _root_lm(m):
    if 'lm' in m['root']:
        m['root']['lm'] = ['P'] if m['root']['lm'] != ['P'] else ['D']
    else:
        m['root']['ob'] = [1 - m['root']['ob'][0], m['root']['ob'][1]]


def _ob_mode(m):
    m['ob_mode'] = 'all' if m['ob_mode'] != 'all' else None


def _flags(m):
    m['flags'] ^= W.F_OBL


def _epoch(m):
    m['epoch'] += 1


MANIFEST_CHANGES = {'root_mask': _root_mask, 'root_lm_or_hasob': _root_lm, 'ob_mode': _ob_mode, 'rule_flag': _flags, 'epoch': _epoch}


def bundle_mutants(rng, bundle, n_bytes, store=None, log=None, publisher_seed=None):
    """Byte-level mutants of a bundle, attacker-signed manifests and transparency forgeries.
    store / log: the Store2 and Log the bundle came from (for the semantic families)."""
    for fam, b in byte_mutants(rng, bundle, n_bytes):
        yield 'bundle_' + fam, b
    b = W.dec_bundle(bundle)
    for name, change in MANIFEST_CHANGES.items():
        man, sig = resign(b['manifest'], change)
        yield 'resign_' + name, W.enc_bundle(man, sig, b['tr'])          # attacker key
        yield 'swap_manifest_' + name, W.enc_bundle(man, b['sig'], b['tr'])   # old signature kept
    tr = b['tr']
    if tr is None or log is None:
        return
    yield 'no_evidence', W.enc_bundle(b['manifest'], b['sig'], None)
    for d in (1, -1, 7):
        if tr['index'] + d >= 0:
            yield 'index', W.enc_bundle(b['manifest'], b['sig'], dict(tr, index=tr['index'] + d))
    for i in range(len(tr['inclusion'])):
        p = list(tr['inclusion'])
        p[i] = _flip(p[i], rng)
        yield 'proof_flip', W.enc_bundle(b['manifest'], b['sig'], dict(tr, inclusion=p))
    if tr['inclusion']:
        yield 'proof_short', W.enc_bundle(b['manifest'], b['sig'], dict(tr, inclusion=tr['inclusion'][:-1]))
    yield 'proof_long', W.enc_bundle(b['manifest'], b['sig'], dict(tr, inclusion=tr['inclusion'] + [X.sha256(b'x')]))
    size = len(log.tree.leaves)
    root = log.tree.root(size)
    import u3_stores as ST
    one = X.sign_checkpoint(ST.ORIGIN, size, root, ST.LOG_SEED, ST.WITNESSES[:1], log.time)
    yield 'one_witness', W.enc_bundle(b['manifest'], b['sig'], dict(tr, checkpoint=one))
    none = X.sign_checkpoint(ST.ORIGIN, size, root, ST.LOG_SEED, [], log.time)
    yield 'no_witness', W.enc_bundle(b['manifest'], b['sig'], dict(tr, checkpoint=none))
    unk = X.sign_checkpoint(ST.ORIGIN, size, root, ST.LOG_SEED, [(nm, ATTACKER) for nm, _ in ST.WITNESSES], log.time)
    yield 'unknown_witness_key', W.enc_bundle(b['manifest'], b['sig'], dict(tr, checkpoint=unk))
    same = X.sign_checkpoint(ST.ORIGIN, size, root, ST.LOG_SEED, [ST.WITNESSES[0]], log.time)
    dup = same[:-1] + b'\n' + same.split(b'\n')[-2] + b'\n'                # the same cosignature line twice
    yield 'duplicate_witness_line', W.enc_bundle(b['manifest'], b['sig'], dict(tr, checkpoint=dup))
    forged_log = X.sign_checkpoint(ST.ORIGIN, size, root, ATTACKER, ST.WITNESSES, log.time)
    yield 'foreign_log_key', W.enc_bundle(b['manifest'], b['sig'], dict(tr, checkpoint=forged_log))
    other_origin = X.sign_checkpoint('evil.example/log', size, root, ST.LOG_SEED, ST.WITNESSES, log.time)
    yield 'other_origin', W.enc_bundle(b['manifest'], b['sig'], dict(tr, checkpoint=other_origin))
    wrong_root = X.sign_checkpoint(ST.ORIGIN, size, X.sha256(root), ST.LOG_SEED, ST.WITNESSES, log.time)
    yield 'checkpoint_other_root', W.enc_bundle(b['manifest'], b['sig'], dict(tr, checkpoint=wrong_root))
    if publisher_seed is not None:
        # split view: the publisher signs a second manifest for the epoch but logs only the first
        for name, change in MANIFEST_CHANGES.items():
            man, sig = resign(b['manifest'], change, publisher_seed)
            yield 'split_view_' + name, W.enc_bundle(man, sig, tr)
