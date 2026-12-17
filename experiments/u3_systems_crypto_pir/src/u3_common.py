import sys; sys.dont_write_bytecode = True
r"""U3 common layer: paths, the read-only import of the U1 / U2 code, small helpers.

U1 and U2 are imported, never edited.  Their scratch folders are redirected into
03_u3_systems/work before anything can be written, so that nothing lands in the earlier
stages (U1's K-Market wrapper goes to work/u1).
"""
import json
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
U3 = HERE.parent
PROJECT = U3.parent
U0 = PROJECT / '00_u0_strategic_architecture'
U1 = PROJECT / '01_u1_theory_compiler'
U2 = PROJECT / '02_u2_data'
EXT = PROJECT / '01_external_data'
SEALED = PROJECT.parent / 'Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027'
RESULTS = U3 / 'results'
WORK = U3 / 'work'
for _p in (str(HERE), str(U2 / 'src'), str(U1 / 'src')):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import u2_common as K  # noqa: E402  (U2, read-only; imports U1 read-only)

C, S, A = K.C, K.S, K.A
K.WORK = WORK
C.WORK = WORK / 'u1'
for _d in (WORK, C.WORK, RESULTS):
    for _ro in (SEALED, U0, U1, U2, EXT):
        assert _ro not in _d.parents and _ro != _d
os.environ.setdefault('GIT_OPTIONAL_LOCKS', '0')
os.environ.setdefault('GIT_NO_LAZY_FETCH', '1')
NA, P, D = A.NA, A.P, A.D
SEED = 20261213


def dump(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=1, ensure_ascii=False, sort_keys=False, default=str), encoding='utf-8')
    return path


def load(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))


def pct(xs, ps=(50, 95, 99)):
    """Percentiles by the nearest-rank rule on the sorted sample, plus mean, max and n."""
    xs = sorted(xs)
    if not xs:
        return {}
    out = {f'p{p}': xs[min(len(xs) - 1, max(0, -(-p * len(xs) // 100) - 1))] for p in ps}
    out.update(mean=sum(xs) / len(xs), max=xs[-1], min=xs[0], n=len(xs))
    return out
