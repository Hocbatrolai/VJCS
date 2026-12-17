import sys; sys.dont_write_bytecode = True
r"""U2 / Checkpoint 2a, ablation -- the corpus store with and without `lift_stop`.

With lift_stop (the configuration of every other table) the action constraints of an identity
stay in its own header; without it they are merged, coarsened, into the split pages above the
identities as in U1.  Same requests as run_c2_iam_cedar.py (same seeds), S1, k = 16, trie.

Output: results/u2_ablation_store_lift.json      Run: python -I -B -X utf8 run_c2_ablation_store.py
"""
import random
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
sys.path.insert(0, str(HERE))
import u2_common as K  # noqa: E402
import u2_iam as I  # noqa: E402
import u2_iam_oracle as O  # noqa: E402
import run_c2_iam_cedar as R  # noqa: E402


def main():
    t0 = time.time()
    docs, _ = I.load_corpus('snapshot')
    names = sorted(docs)
    w4 = I.W4(I.load_registry(), K.SEED + 51)
    rng = random.Random(K.SEED + 52)
    picks = [rng.choice(names) for _ in range(2000)]
    reqs = [w4.requests([docs[nm]], 1, principal='role/' + nm)[0] for nm in picks]
    items = []
    for nm, r in zip(picks, reqs):
        cls = O.decide([docs[nm]], r)
        items.append((I.ctx_of(r), R.WANT2[cls], cls))
    idents = [('role/' + nm, [docs[nm]]) for nm in names]
    res = {'requests': len(items), 'layout': 'trie', 'k': 16, 'header_cap': 64}
    for flag in (True, False):
        tree = I.store_tree('corpus', idents, 'trie', lift_stop=flag)
        e = I.engine(tree)
        rows = R.run_tree(e, tree, items, ('S1',), None)
        res['lift_stop' if flag else 'lifted_through_the_split_pages'] = {
            'mismatches': sum(r['bad'] for r in rows), 'certificates_rejected': sum(r['rejected'] for r in rows),
            'mean_pages_S1': R.mean(rows, 'S1'), 'mean_bytes_S1': R.mean(rows, 'bytes'), 'index_pages': len(e.pages),
            'index_bytes': sum(pg.size for pg in e.pages.values()), 'max_page_bytes': e.max_page,
            'by_class': R.by_class(rows, ('S1',))}
        print(flag, {k: v for k, v in res['lift_stop' if flag else 'lifted_through_the_split_pages'].items() if k != 'by_class'}, flush=True)
    res['seconds'] = round(time.time() - t0, 1)
    K.dump(K.RESULTS / 'u2_ablation_store_lift.json', res)


if __name__ == '__main__':
    main()
