import sys; sys.dont_write_bytecode = True
r"""Fixed synthetic XACML 3.0 cases for U1 (engine parity, golden vectors, tests).

Every case is (policy text, [requests]).  Groups:

  ob_*    which obligations a decision carries ('first' against 'all'); the thirteen U0 cases
          rebuilt with the construction kit, plus policy-set and advice forms;
  f5_*    the Obligation-Indeterminate rule F5 of Section 7.18 and its typing, the Balana
          deviation D13, and the fail-open of permit-unless-deny;
  wr_*    witness reordering: which rule supplies the obligations when several rules of a
          (possibly ordered) overrides policy return the decision;
  ooa_*, col_*   only-one-applicable and the collapse algorithms;
  az_*    AZ-TYPE: the type of an Indeterminate that leaves a Policy or PolicySet (AuthzForce);
  b4_*    D4-O: obligations lost by Balana's deny-overrides policy combining;
  b8_*    D8 holds for Balana's deny-overrides policy combining and not for its mirror;
  fc_*    AZ-FC: the first carrier of AuthzForce.
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import u1_compiler as C  # noqa: E402
from u1_xml import (key, match, target, is_in, eq1, c_not, c_and, c_or, ob, rule, policy, pset, doc)  # noqa: E402,F401

KA, KB, KM = key('s', 'a'), key('r', 'b'), key('s', 'missing')
R_A = C.Request({KA: ('a',)})                 # the usual request: a = {a}, everything else absent
R_AB = C.Request({KA: ('a',), KB: ('b',)})
R_NONE = C.Request({})
R_M = C.Request({KA: ('a',), KM: ('m',)})     # the 'missing' attribute is present
R_M2 = C.Request({KA: ('a',), KM: ('m', 'n')})


def _rob(rid, eff, ob_eff=None, **kw):
    return rule(rid, eff, obs=[ob('O', 'ob-' + rid, ob_eff or eff, ('src', rid))], **kw)


def _bad(oid, eff, kind='O', form='d'):
    """An expression whose second assignment is Indeterminate when the attribute is absent."""
    return ob(kind, oid, eff, ('src', oid), ('who', (form, KM, True)))


def cases():
    two_d = [_rob('R1', 'D'), _rob('R2', 'D'), _rob('R3', 'P')]
    two_p = [_rob('R1', 'P'), _rob('R2', 'P'), _rob('R3', 'D')]
    out = {
        'ob_do_two_deny': policy('p', 'DO', two_d),
        'ob_ordered_do_two_deny': policy('p', 'DO', two_d, ordered=True),
        'ob_legacy_do_two_deny': policy('p', 'LDO_R', two_d),
        'ob_po_two_permit': policy('p', 'PO', two_p),
        'ob_ordered_po_two_permit': policy('p', 'PO', two_p, ordered=True),
        'ob_do_only_permits': policy('p', 'DO', [_rob('R1', 'P'), _rob('R2', 'P')]),
        'ob_dup_two_permit': policy('p', 'DUP', two_p),
        'ob_dup_no_permit': policy('p', 'DUP', [_rob('R1', 'D'), _rob('R2', 'D')]),
        'ob_pud_two_deny': policy('p', 'PUD', two_d),
        'ob_pud_no_deny': policy('p', 'PUD', [_rob('R1', 'P'), _rob('R2', 'P')]),
        'ob_fa_two_deny': policy('p', 'FA', [_rob('R1', 'D'), _rob('R2', 'D')]),
        'ob_wrong_effect': policy('p', 'DO', [_rob('R1', 'D', 'P'), _rob('R2', 'P', 'D')]),
    }

    def inner(pid, alg='DO'):
        return policy(pid, alg, [_rob(pid + '-R', 'D')], obs=[ob('O', 'ob-' + pid, 'D', ('src', pid))])

    for nm, alg, od in (('ob_ps_do_two_deny', 'DO', False), ('ob_ps_legacy_do_two_deny', 'LDO_P', False),
                        ('ob_ps_ordered_do_two_deny', 'DO', True), ('ob_ps_dup_no_permit', 'DUP', False),
                        ('ob_ps_fa_two_deny', 'FA', False)):
        out[nm] = pset('ps', alg, [inner('PA'), inner('PB')], ordered=od,
                       obs=[ob('A', 'adv-ps', 'D', ('src', 'ps'))])
    reqs = {nm: [R_A] for nm in out}

    # ---- F5: Obligation-Indeterminate, its type, D13, fail-open
    f5 = {
        'f5_rule_deny_do': policy('p', 'DO', [rule('R1', 'D', obs=[_bad('ob-R1', 'D')]), _rob('R2', 'P')]),
        'f5_rule_advice_do': policy('p', 'DO', [rule('R1', 'D', obs=[_bad('adv-R1', 'D', 'A')]), _rob('R2', 'P')]),
        'f5_rule_deny_alone': policy('p', 'DO', [rule('R1', 'D', obs=[_bad('ob-R1', 'D')])]),
        'f5_one_and_only': policy('p', 'DO', [rule('R1', 'D', obs=[_bad('ob-R1', 'D', form='1')])]),
        'f5_wrong_effect_harmless': policy('p', 'DO', [rule('R1', 'D', obs=[_bad('ob-R1', 'P')])]),
        # typing: I{D} + D under permit-overrides is D; any other type would give Indeterminate
        'f5_type_deny': policy('p', 'PO', [rule('R1', 'D', obs=[_bad('ob-R1', 'D')]), _rob('R2', 'D')]),
        'f5_type_permit': policy('p', 'DO', [rule('R1', 'P', obs=[_bad('ob-R1', 'P')]), _rob('R2', 'P')]),
        # fail-open: the standard turns the Deny rule into I{D}, and permit-unless-deny into Permit
        'f5_failopen_pud': policy('p', 'PUD', [rule('R1', 'D', obs=[_bad('ob-R1', 'D')])]),
        'f5_failopen_pud_policy': pset('ps', 'PUD', [policy('PA', 'DO', [rule('R1', 'D')],
                                                             obs=[_bad('ob-PA', 'D')])]),
        'f5_failsafe_dup': policy('p', 'DUP', [rule('R1', 'P', obs=[_bad('ob-R1', 'P')])]),
        'f5_policy_level': policy('p', 'DO', [rule('R1', 'D')], obs=[_bad('ob-p', 'D')]),
        'f5_policyset_level': pset('ps', 'DO', [policy('PA', 'DO', [rule('R1', 'D')])], obs=[_bad('ob-ps', 'D')]),
        'f5_fa_skips_to_next': policy('p', 'FA', [rule('R1', 'D', obs=[_bad('ob-R1', 'D')]), _rob('R2', 'P')]),
    }
    out.update(f5)
    reqs.update({nm: [R_A, R_M, R_M2] for nm in f5})

    # ---- witness reordering under overrides algorithms
    ta = target([[match(KA, 'a')]])
    wr = {}
    for od in (False, True):
        tag = 'ordered_' if od else ''
        wr[f'wr_{tag}po_target_then_plain'] = policy('p', 'PO', [_rob('R1', 'P', tgt=ta), _rob('R2', 'P')], ordered=od)
        wr[f'wr_{tag}po_plain_then_target'] = policy('p', 'PO', [_rob('R1', 'P'), _rob('R2', 'P', tgt=ta)], ordered=od)
        wr[f'wr_{tag}po_two_targets'] = policy('p', 'PO', [_rob('R1', 'P', tgt=ta), _rob('R2', 'P', tgt=ta)], ordered=od)
        wr[f'wr_{tag}po_mixed_effects'] = policy('p', 'PO', [_rob('R1', 'P', tgt=ta), _rob('R2', 'D'),
                                                               _rob('R3', 'P')], ordered=od)
        wr[f'wr_{tag}do_target_then_plain'] = policy('p', 'DO', [_rob('R1', 'D', tgt=ta), _rob('R2', 'D')], ordered=od)
        wr[f'wr_{tag}do_mixed_effects'] = policy('p', 'DO', [_rob('R1', 'D', tgt=ta), _rob('R2', 'P'),
                                                               _rob('R3', 'D')], ordered=od)
        wr[f'wr_{tag}po_condition_then_plain'] = policy('p', 'PO', [_rob('R1', 'P', cond=is_in(KA, 'a')),
                                                                     _rob('R2', 'P')], ordered=od)
        wr[f'wr_{tag}ps_po_target_then_plain'] = pset('ps', 'PO', [
            policy('PA', 'PO', [_rob('RA', 'P')], tgt=ta, obs=[ob('O', 'ob-PA', 'P', ('src', 'PA'))]),
            policy('PB', 'PO', [_rob('RB', 'P')], obs=[ob('O', 'ob-PB', 'P', ('src', 'PB'))])], ordered=od)
    wr['wr_dup_target_then_plain'] = policy('p', 'DUP', [_rob('R1', 'P', tgt=ta), _rob('R2', 'P')])
    wr['wr_pud_target_then_plain'] = policy('p', 'PUD', [_rob('R1', 'D', tgt=ta), _rob('R2', 'D')])
    wr['wr_fa_target_then_plain'] = policy('p', 'FA', [_rob('R1', 'P', tgt=ta), _rob('R2', 'P')])
    out.update(wr)
    reqs.update({nm: [R_A, R_NONE] for nm in wr})

    # ---- only-one-applicable and collapse algorithms
    tb = target([[match(KB, 'b')]])
    misc = {
        'ooa_one': pset('ps', 'OOA', [policy('PA', 'DO', [_rob('RA', 'D')], tgt=ta),
                                      policy('PB', 'PO', [_rob('RB', 'P')], tgt=tb)]),
        'ooa_none_is_na': pset('ps', 'OOA', [policy('PA', 'DO', [_rob('RA', 'D')], tgt=tb)]),
        'ooa_mbp': pset('ps', 'OOA', [policy('PA', 'DO', [_rob('RA', 'D')], tgt=target([[match(KM, 'm', True)]])),
                                      policy('PB', 'PO', [_rob('RB', 'P')], tgt=ta)]),
        'col_dup_of_na': pset('ps', 'DUP', [policy('PA', 'PO', [_rob('RA', 'P')], tgt=tb)]),
        'col_pud_of_na': pset('ps', 'PUD', [policy('PA', 'DO', [_rob('RA', 'D')], tgt=tb)]),
        'col_dup_under_do': pset('ps', 'DO', [pset('inner', 'DUP', [policy('PA', 'PO', [_rob('RA', 'P')], tgt=tb)],
                                                   tgt=target([[match(KM, 'm', True)]])),
                                              policy('PB', 'PO', [_rob('RB', 'P')])]),
    }
    out.update(misc)
    reqs.update({nm: [R_A, R_AB, R_NONE, R_M] for nm in misc})
    # ---- AZ-TYPE: [a decided sibling, a child that is Indeterminate of the same effect]
    tm = target([[match(KM, 'm', True)]])                      # Indeterminate when 'missing' is absent
    two = C.Request({KA: ('a', 'b')})                           # one-and-only fails on this bag
    az = {}
    for par, eff in (('PO', 'D'), ('DO', 'P')):
        bad = rule('bad', eff, cond=eq1(KA, 'a'))
        sib = policy('PA', 'FA', [rule('ok', eff)], obs=[ob('O', 'ob-PA', eff, ('src', 'PA'))])
        kids = {
            'policy_do': policy('PB', 'DO', [bad]),
            'policy_po': policy('PB', 'PO', [bad]),
            'policy_fa': policy('PB', 'FA', [bad]),
            'policy_target_u': policy('PB', 'FA', [rule('r', eff)], tgt=tm),
            'set_of_target_u': pset('SI', 'PO', [policy('PB', 'FA', [rule('r', eff)], tgt=tm)]),
            'set_fa_of_policy': pset('SI', 'FA', [policy('PB', 'FA', [bad])]),
            'policy_f5_own': policy('PB', 'FA', [rule('r', eff)], obs=[_bad('ob-PB', eff)]),
            'rule_f5': policy('PB', 'FA', [rule('r', eff, obs=[_bad('ob-r', eff)])]),
        }
        for nm, kid in kids.items():
            az[f'az_{par.lower()}_{nm}_last'] = pset('ps', par, [sib, kid])
            az[f'az_{par.lower()}_{nm}_first'] = pset('ps', par, [kid, sib])
        az[f'az_rule_level_{par.lower()}'] = policy('p', par, [rule('ok', eff), bad])
    out.update(az)
    reqs.update({nm: [two] for nm in az})

    # ---- D4-O: a child with an Indeterminate target ahead of the child that denies
    den = policy('PD', 'FA', [_rob('RD', 'D')], obs=[ob('O', 'ob-PD', 'D', ('src', 'PD')),
                                                    ob('A', 'adv-PD', 'D', ('src', 'PD'))])
    per = policy('PP', 'FA', [_rob('RP', 'P')])
    ind = policy('PI', 'FA', [rule('RI', 'P')], tgt=tm)
    b4 = {
        'b4_do_indeterminate_then_deny': pset('ps', 'DO', [ind, den], obs=[ob('O', 'ob-ps', 'D', ('src', 'ps'))]),
        'b4_do_deny_then_indeterminate': pset('ps', 'DO', [den, ind], obs=[ob('O', 'ob-ps', 'D', ('src', 'ps'))]),
        'b4_do_indeterminate_then_permit': pset('ps', 'DO', [ind, per]),
        'b4_ordered_do_indeterminate_then_deny': pset('ps', 'DO', [ind, den], ordered=True),
        'b4_nested': pset('top', 'FA', [pset('ps', 'DO', [ind, den])], obs=[ob('O', 'ob-top', 'D', ('src', 'top'))]),
        'b4_po_indeterminate_then_permit': pset('ps', 'PO', [ind, per]),
    }
    out.update(b4)
    reqs.update({nm: [R_A, R_M] for nm in b4})

    # ---- AZ-TYPE keeps the type when the target of the vertex itself is Indeterminate
    az2 = {}
    for par, eff in (('PO', 'D'), ('DO', 'P')):
        sib = policy('PA', 'FA', [rule('ok', eff)], obs=[ob('O', 'ob-PA', eff, ('src', 'PA'))])
        kid = policy('PB', par, [rule('bad', eff, cond=eq1(KA, 'a'))], tgt=tm)
        az2[f'az_{par.lower()}_inner_indeterminate_and_target_u_last'] = pset('ps', par, [sib, kid])
        az2[f'az_{par.lower()}_inner_indeterminate_and_target_u_first'] = pset('ps', par, [kid, sib])
    out.update(az2)
    reqs.update({nm: [two] for nm in az2})

    # ---- D8: (Indeterminate{D}, Permit) under policy deny-overrides, and the mirror inputs
    def typed(pid, v):
        if v in ('P', 'D'):
            return policy(pid, 'DO', [rule(pid + 'r', v)])
        return policy(pid, 'DO', [rule(pid + 'r', 'P' if v == 'IP' else 'D', cond=eq1(KA, 'a'))])

    b8 = {}
    for alg, pairs in (('DO', (('P', 'ID'), ('ID', 'P'), ('IP', 'ID'), ('ID', 'IP'))),
                       ('PO', (('D', 'IP'), ('IP', 'D'), ('IP', 'ID'), ('ID', 'IP')))):
        for x, y in pairs:
            b8[f'b8_{alg.lower()}_{x.lower()}_{y.lower()}'] = pset('ps', alg, [typed('c0', x), typed('c1', y)])
    out.update(b8)
    reqs.update({nm: [two] for nm in b8})

    # ---- AZ-FC: the first rule of the decision that carries an expression for it
    plain_p, plain_d = rule('R1', 'P'), rule('R1', 'D')
    fc = {
        'fc_po_second_carries': policy('p', 'PO', [plain_p, _rob('R2', 'P'), _rob('R3', 'P')]),
        'fc_ordered_po_second_carries': policy('p', 'PO', [plain_p, _rob('R2', 'P')], ordered=True),
        'fc_do_second_carries': policy('p', 'DO', [plain_d, _rob('R2', 'D'), _rob('R3', 'D')]),
        'fc_ordered_do_second_carries': policy('p', 'DO', [plain_d, _rob('R2', 'D')], ordered=True),
        'fc_dup_second_carries': policy('p', 'DUP', [plain_p, _rob('R2', 'P')]),
        'fc_pud_second_carries': policy('p', 'PUD', [plain_d, _rob('R2', 'D')]),
        'fc_fa_second_carries': policy('p', 'FA', [plain_p, _rob('R2', 'P')]),
        'fc_other_effect_is_no_carrier': policy('p', 'PO', [_rob('R1', 'P', 'D'), _rob('R2', 'P')]),
        'fc_non_overriding_effect': policy('p', 'DO', [plain_p, _rob('R2', 'P'), _rob('R3', 'P')]),
        'fc_failing_carrier_is_passed': policy('p', 'PO', [rule('R1', 'P', obs=[_bad('ob-R1', 'P')]), _rob('R2', 'P')]),
        'fc_policy_level_has_no_carrier_rule': pset('ps', 'PO', [policy('PA', 'FA', [plain_p]),
                                                                  policy('PB', 'FA', [_rob('RB', 'P')])]),
    }
    out.update(fc)
    reqs.update({nm: [R_A] for nm in fc})
    return {nm: (doc(xml), reqs[nm]) for nm, xml in out.items()}
