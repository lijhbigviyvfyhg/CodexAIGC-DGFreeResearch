"""Initialize the long-term SQLite research database.

The script is idempotent.  It creates schema only and never deletes rows.
"""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path


ROOT = Path(__file__).resolve().parent
DB_PATH = ROOT / "CodexAIGC.research.sqlite3"
PAPERS_JSON = ROOT / "CodexAIGC.literature_work" / "CodexAIGC.papers.json"
BINARY_CUBIC_PAPERS_JSON = (
    ROOT
    / "CodexAIGC.binary_cubic_boundary"
    / "CodexAIGC.literature"
    / "CodexAIGC.papers.json"
)
SEMIFREE_BOUNDARY_PAPERS_JSON = (
    ROOT
    / "CodexAIGC.semifree_undecidability_boundary"
    / "CodexAIGC.papers.json"
)
Q005_FRONTIER2_PAPERS_JSON = (
    ROOT
    / "CodexAIGC.q005_frontier2"
    / "CodexAIGC.papers.json"
)


SCHEMA = r"""
PRAGMA foreign_keys = ON;

CREATE TABLE IF NOT EXISTS results (
    result_id TEXT PRIMARY KEY,
    title TEXT NOT NULL,
    statement TEXT NOT NULL,
    status TEXT NOT NULL CHECK (status IN
        ('question', 'conjectural', 'computed', 'proved', 'verified', 'refuted', 'superseded')),
    importance INTEGER NOT NULL CHECK (importance BETWEEN 1 AND 5),
    relevance INTEGER NOT NULL CHECK (relevance BETWEEN 1 AND 5),
    assumptions TEXT NOT NULL DEFAULT '',
    evidence TEXT NOT NULL DEFAULT '',
    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
);

CREATE TABLE IF NOT EXISTS papers (
    title TEXT PRIMARY KEY,
    status TEXT NOT NULL CHECK (status IN
        ('already_read', 'already_found', 'already_downloaded', 'needs_download', 'download_failed')),
    authors TEXT NOT NULL DEFAULT '[]',
    arxiv_id TEXT,
    year_or_version_date TEXT,
    subject_area TEXT,
    source_url TEXT,
    local_path TEXT,
    download_attempts TEXT NOT NULL DEFAULT '',
    found_from TEXT NOT NULL DEFAULT '',
    cited_by_read_papers TEXT NOT NULL DEFAULT '[]',
    related TEXT NOT NULL DEFAULT '',
    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
);

CREATE TABLE IF NOT EXISTS experiments (
    experiment_id TEXT PRIMARY KEY,
    objective TEXT NOT NULL,
    convention TEXT NOT NULL,
    implementation_path TEXT,
    result_path TEXT,
    status TEXT NOT NULL CHECK (status IN ('planned', 'running', 'completed', 'failed', 'superseded')),
    verification TEXT NOT NULL DEFAULT '',
    artifact_hash TEXT,
    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
);

CREATE TABLE IF NOT EXISTS sessions (
    session_id TEXT PRIMARY KEY,
    started_at TEXT NOT NULL,
    ended_at TEXT,
    summary TEXT NOT NULL,
    artifacts TEXT NOT NULL DEFAULT '[]',
    unresolved TEXT NOT NULL DEFAULT '[]'
);

CREATE TABLE IF NOT EXISTS dependencies (
    source_result_id TEXT NOT NULL REFERENCES results(result_id),
    target_result_id TEXT NOT NULL REFERENCES results(result_id),
    relation TEXT NOT NULL,
    PRIMARY KEY (source_result_id, target_result_id, relation)
);

CREATE INDEX IF NOT EXISTS idx_results_status_priority
    ON results(status, importance DESC, relevance DESC);
CREATE INDEX IF NOT EXISTS idx_experiments_status
    ON experiments(status);
CREATE INDEX IF NOT EXISTS idx_papers_status
    ON papers(status);

CREATE VIEW IF NOT EXISTS ranked_results AS
SELECT
    result_id,
    title,
    statement,
    status,
    importance,
    relevance,
    importance * relevance AS priority_score,
    evidence,
    updated_at
FROM results
WHERE status <> 'question';

CREATE VIEW IF NOT EXISTS open_questions AS
SELECT
    result_id,
    title,
    statement,
    importance,
    relevance,
    importance * relevance AS priority_score,
    assumptions,
    evidence,
    updated_at
FROM results
WHERE status = 'question';
"""


def main() -> None:
    with sqlite3.connect(DB_PATH) as connection:
        connection.executescript(SCHEMA)
        connection.execute(
            """
            UPDATE dependencies
            SET relation='rank-zero reduction at R037 later completed by R040/R041 for'
            WHERE source_result_id='R037'
              AND target_result_id='Q004'
              AND relation='rank-zero boundary reduced to imperfect small-characteristic tables for'
            """
        )
        connection.executemany(
            """
            INSERT OR IGNORE INTO results
                (result_id, title, statement, status, importance, relevance, assumptions, evidence)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    "R001",
                    "Linear indecomposable terms occur",
                    "For generator degrees (1,1,2), d(x) and d(y) may contain z.",
                    "proved",
                    5,
                    5,
                    "Cohomological differential of degree +1.",
                    "Degree count.",
                ),
                (
                    "R002",
                    "The automorphism group is triangular",
                    "A graded automorphism can translate z by a quadratic word in x,y.",
                    "proved",
                    5,
                    5,
                    "Fixed weighted generator multiset (1,1,2).",
                    "Free-algebra universal property; detailed proof pending.",
                ),
                (
                    "Q001",
                    "Exact F2 orbit census",
                    "Compute all DG-isomorphism classes for degrees (1,1,2) over F2.",
                    "question",
                    5,
                    5,
                    "Unital connected tensor algebra; not necessarily minimal.",
                    "Two independent enumerators running.",
                ),
                (
                    "R003",
                    "Standard grading dualizes to associative algebras",
                    "For T(V) with V in degree one, d^2=0 is coassociativity of d|V; finite duality gives associative nonunital algebras, not necessarily commutative ones.",
                    "proved",
                    5,
                    5,
                    "The underlying graded algebra is the free associative tensor algebra.",
                    "Direct Leibniz calculation and the counterexample d(x)=x^2, d(y)=xy; Rethlas verification active.",
                ),
                (
                    "R004",
                    "Exact F2 weighted orbit census",
                    "There are 1096 square-zero differentials and 80 DG-isomorphism classes for generator degrees (1,1,2); 1000/78 are minimal and 96/2 are nonminimal.",
                    "verified",
                    5,
                    5,
                    "F2; unital connected tensor algebra; degree-preserving DG isomorphisms.",
                    "Two independent exhaustive implementations; Burnside fixed-point sum 7680.",
                ),
                (
                    "R005",
                    "Two nonminimal normal forms",
                    "The rank-one indecomposable stratum has normal forms (z,0,0) and (z,w^2,0).",
                    "proved",
                    5,
                    5,
                    "F2 and generator degrees (1,1,2).",
                    "Theoretical reduction plus two independent orbit computations.",
                ),
                (
                    "R006",
                    "Minimal weighted classification by Hochschild data",
                    "Minimal (1,1,2) objects over F2 are classified by a two-dimensional associative nonunital algebra B, an ordered pair of multiplicative characters, and a class in the actual nonunital bar cohomology HH^3_nu(B, _chiL F2_chiR), modulo isomorphism.",
                    "proved",
                    5,
                    5,
                    "F2; unital connected tensor algebra; minimal differential; degree-preserving DG isomorphisms.",
                    "Direct tensor-word calculation; character and Hochschild-coboundary identification; Rethlas verification pending.",
                ),
                (
                    "R007",
                    "Lean certificate for the standard noncommutative dual",
                    "The coalgebra Delta(x)=x tensor x, Delta(y)=x tensor y is coassociative and its two-dimensional F2 dual is associative but noncommutative.",
                    "verified",
                    5,
                    5,
                    "Finite coefficient model over F2; this certifies the explicit counterexample, not the whole classification theorem.",
                    "Lean 4.31.0 compilation of CodexAIGC.StandardDualCounterexample.lean with no Mathlib dependency.",
                ),
                (
                    "R008",
                    "Coproduct and finite-dual dictionary",
                    "The coproduct of connected unital tensor DG algebras is T(V direct-sum W) with the block differential; in the standard finite-dimensional case this is coalgebra direct sum and dual nonunital-algebra direct product.",
                    "proved",
                    4,
                    5,
                    "Connected cochain unital tensor DG algebras and degree-preserving DG maps.",
                    "Direct verification of the free-product universal property and indecomposable graded dimensions.",
                ),
                (
                    "R009",
                    "Rethlas independent finite certificate audit",
                    "A Rethlas-generated auditor independently reconstructs the weighted word spaces, all square-zero states, the 96-element action, all 80 orbits, and the 96-entry Burnside fixed-point vector.",
                    "verified",
                    4,
                    5,
                    "F2; degrees (1,1,2); the auditor does not import either original enumerator.",
                    "Local rerun returned audit=PASS, 1096 states, 80 orbits, and Burnside sum 7680.",
                ),
                (
                    "R010",
                    "Human-readable minimal classification table",
                    "The 78 minimal DG classes split over eight two-dimensional associative F2-algebras with orbit contributions 52,5,2,4,4,5,1,5; every theoretical Hochschild/Aut orbit matches one frozen DG orbit.",
                    "verified",
                    5,
                    5,
                    "F2; minimal type (1,1,2); the Hochschild classification theorem is used as conceptual input.",
                    "Exact characters, HH^3 dimensions, Aut actions, and 78/78 representative matching in CodexAIGC.minimal_classification.",
                ),
                (
                    "R011",
                    "Explicit reduction of the paper's Section 4 classification",
                    "Over an algebraically closed field of characteristic zero, B3,B7,B10 are isomorphic; B4,B9,B11 are isomorphic; B5,B8 are isomorphic; and the advertised two-parameter family assumes only four isomorphism values.",
                    "verified",
                    5,
                    4,
                    "The field is algebraically closed of characteristic zero; the nonunital two-dimensional associative multiplication tables are those printed in arXiv:1805.02001v1.",
                    "Explicit invertible changes of basis plus a symbolic verifier: 12 associativity checks, 12 normal-form reductions, 5 duplicate isomorphisms, and 4 parameter strata.",
                ),
                (
                    "R012",
                    "Lean certificate for normalized rank-one coefficients",
                    "In the normalized rank-one F2 ansatz, all twelve coefficients of d^2(w) vanish exactly in the two cases A=B=C=0 and D in {0,1}; their degree-one closed-vector sets have different cardinalities.",
                    "verified",
                    5,
                    5,
                    "F2 and the already-established rank-one normalized ansatz dv=z, dz=0, dw=A v^2+B vw+C wv+D w^2; the Lean file does not formalize the preceding change of generators.",
                    "Lean 4.31.0 compilation without Mathlib, sorry, admit, or axioms; finite coefficient expansion and closed-vector obstruction.",
                ),
                (
                    "R013",
                    "General-field weighted rank-one and minimal framework",
                    "For generator degrees (1,1,2) over every field, the rank-one stratum has exactly the normal forms (z,0,0) and (z,w^2,0). General automorphisms include z scaling; minimal data use dz=t+chiL z-z chiR and the Hochschild class is also quotiented by k-times scaling.",
                    "verified",
                    5,
                    5,
                    "Arbitrary base field; connected cochain unital tensor algebra; degree-preserving DG isomorphisms. The field-by-field explicit minimal orbit table is not claimed.",
                    "Coordinate-free derivation plus an integer-coefficient signed 53-slot symbolic audit; characteristic-two specialization agrees with the F2 equations.",
                ),
                (
                    "R014",
                    "Krull--Schmidt and cancellation in the standard layer",
                    "For standard all-degree-one tensor DG algebras over every field, coproduct isoclasses form the free commutative monoid on directly indecomposable classes; Krull--Schmidt uniqueness and cancellation hold.",
                    "proved",
                    5,
                    4,
                    "Finite-dimensional degree-one generator space; DG isomorphism rather than quasi-isomorphism.",
                    "Finite duality plus Bordemann, Theorem 4.3, for indecomposable-ideal decompositions of finite-dimensional algebras.",
                ),
                (
                    "R015",
                    "Finite F2 coproduct factorization census",
                    "Among the 80 F2 classes of profile (1,1,2), exactly 18 are coproduct-decomposable and 62 are indecomposable; there are 22 block witnesses and no recursive atomic-factorization ambiguity in the computed profile window.",
                    "verified",
                    4,
                    5,
                    "F2; profiles (1), (2), (1,1), (1,2), and target (1,1,2); this finite window does not prove general weighted cancellation.",
                    "Exhaustive proper-profile orbit tables and replayable block-sum factorization audit in CodexAIGC.coproduct_structure.",
                ),
                (
                    "R016",
                    "Rethlas repaired full-blueprint verification",
                    "A complete Rethlas generation-verification-repair loop independently audited the standard dictionary, weighted parameter/action model, two nonminimal forms, exact census, and coproduct dictionary; the repaired blueprint passed with no critical errors or gaps.",
                    "verified",
                    4,
                    5,
                    "The verdict applies to the repaired blueprint, not to every claim in arXiv:1805.02001v1.",
                    "Initial run 20260825T150825Z_b1e7bd14495f was wrong on one index quotation and one proof scope; repaired run 20260825T152232Z_b1e7bd14495f returned correct.",
                ),
                (
                    "R017",
                    "Exact nonunital Hochschild and restricted A-infinity convention",
                    "The minimal cubic complex is C^n_nu=Hom(B^tensor n,_chiL k_chiR). It is the normalized Hochschild complex of the external unitization B^+=k direct-sum B and computes Ext over (B^+)^e, not an unspecified Ext over a nonunital B^e. The marked split three-dimensional extension must retain the supported m3 class.",
                    "proved",
                    5,
                    5,
                    "Possibly nonunital B; zero characters allowed; the A-infinity statement fixes graded dimension 2t^0+t^-1 and the minimal uncurved nonunital category, in which degree forces all isomorphisms to have only F_1,F_2.",
                    "Explicit cochain comparison, contravariant basis-change calculation, zero-algebra counterexample, and direct Stasheff support check.",
                ),
                (
                    "R018",
                    "Exact F3 weighted orbit census",
                    "For F3 and profile (1,1,2), there are 19809 square-zero differentials and 190 DG-isomorphism classes: 17865/188 minimal and 1944/2 nonminimal. The minimal layer has 121 based associative products in eight algebra blocks with contributions 162,5,2,4,4,5,5,1.",
                    "verified",
                    5,
                    5,
                    "F3; connected cochain unital tensor algebra; degree-preserving DG isomorphisms; no literal 3^22 scan.",
                    "Structured Hochschild quotient and direct action of the full 7776-element group agree; free-word d^2 and intertwining checks, orbit-stabilizer, and frozen manifest pass.",
                ),
                (
                    "R019",
                    "Clean Rethlas verification of the minimal Hochschild classification",
                    "A second Rethlas audit independently verifies the minimal (B,chiL,chiR,[t]) classification and reproduces 28 based products, 8 algebra blocks, 1000 minimal parameter points, 78 DG orbits, and block contributions 52,5,2,4,4,5,1,5. A generated-Markdown escaping defect was archived and deterministically repaired before a fresh clean verifier verdict.",
                    "verified",
                    4,
                    5,
                    "F2 minimal profile (1,1,2). The clean verdict applies only to the recovered zero-control-character blueprint SHA256 d4a485bb25400a719962c5e5b6d46c05fb5ad019d93c9ffd35696d628db59504.",
                    "Clean verifier run 20260825T162539Z_903cce37a123 returned correct with zero errors and gaps; verification JSON SHA256 9799efd5065850dd253af99187b7b9428b9a1ab8bb793808daaa93874de9709a. The corrupt artifact is retained separately.",
                ),
                (
                    "R020",
                    "Exact F2 profile (1,2,2) orbit and coproduct census",
                    "For F2 and profile (1,2,2), there are exactly 128 square-zero differentials and 18 DG-isomorphism classes under the full 24-element graded automorphism group. Exactly 7 classes are coproduct-decomposable and 11 are indecomposable; no cancellation counterexample occurs inside the fixed total-profile search.",
                    "verified",
                    4,
                    4,
                    "F2; connected cochain tensor DG algebra; degree-preserving strict DG isomorphisms. The cancellation search is bounded to total profile (1,2,2) and is not a general theorem.",
                    "Two independent exhaustive implementations; all 8192 candidates and 24^2 action products; 27 free-word slots; Burnside sum 432; orbit, factorization, and atomic-multiset equality.",
                ),
                (
                    "R021",
                    "General finite weighted-profile orbit theorem",
                    "For every finite positive generator profile m, strict connected DG tensor-algebra isomorphism classes are exactly the quadratic square-zero locus Z_m(k) modulo the full triangular graded automorphism group G_m(k). Word dimensions, candidate and minimal-candidate dimensions, natural equation-slot count, and finite-field group orders have closed formulas.",
                    "proved",
                    5,
                    5,
                    "Arbitrary field; finite positive generator profile; connected unital tensor algebra; degree-preserving strict DG isomorphisms, not quasi-isomorphisms.",
                    "Free-algebra universal property and indecomposable quotient; explicit-word regression checker recovers M/E/|G|=22/53/96 for (1,1,2) and 13/27/24 for (1,2,2).",
                ),
                (
                    "R022",
                    "Lean certificate for rank-one normalization",
                    "Over F2, every nonzero linear indecomposable differential in profile (1,1,2) admits an adapted basis and the involutive change z'=z+q(v), yielding d(v)=z', d(z')=0, and no z' component in d(w); the residual stabilizer fixes the unique nonzero kernel vector.",
                    "verified",
                    5,
                    5,
                    "Finite-coordinate F2 model. The induced transformation on every quadratic tensor-basis coefficient and the ambient tensor-algebra DG-isomorphism theorem are not packaged in Lean.",
                    "Lean 4.31.0 compilation of CodexAIGC.RankOneNormalization.lean with no Mathlib, sorry, admit, or axioms.",
                ),
                (
                    "R023",
                    "Corrected Proposition 6.2 boundary and rank-one Calabi-Yau result",
                    "Under Proposition 6.2's hypotheses, A is Gorenstein for n=0 or n=1 and non-Gorenstein only for n>=2, while its Koszul and homologically smooth conclusions remain valid. Moreover T_k(x), |x|=1, d=0 is 0-Calabi-Yau, so Remark 6.3 is false in rank one.",
                    "proved",
                    5,
                    5,
                    "The n=0 statement applies when zero generators are admitted. Calabi-Yau is computed using the standard graded opposite and right A^e-module convention.",
                    "Complete RHom dimensions; explicit two-term A^e resolution; Q and F2 PBW/right-linearity checks; targeted primary-source comparison with arXiv:1711.01156v1.",
                ),
                (
                    "R024",
                    "Exact F5 weighted orbit census",
                    "For F5 and profile (1,1,2), there are 807025 square-zero differentials and 905 strict DG-isomorphism classes: 732025/903 minimal and 75000/2 nonminimal. The minimal layer has 793 based associative products in eight blocks contributing 877,5,2,4,4,5,5,1.",
                    "verified",
                    5,
                    5,
                    "F5; connected cochain unital tensor algebra; strict degree-preserving DG isomorphisms; structural filtering rather than a literal 5^22 scan.",
                    "All 732025 legal minimal points closed under full-group generators; bijection with block/nonunital-bar-HH3 representatives; independent zero-block Burnside computation; two nonminimal orbits.",
                ),
                (
                    "R025",
                    "Further bounded F2 coproduct and cancellation windows",
                    "Seven additional F2 profiles have exact orbit and coproduct-factorization tables. Every recursive atomic multiset is unambiguous, and 57 fixed-common-factor stabilization maps yield no cancellation counterexample.",
                    "verified",
                    4,
                    4,
                    "Only the target profiles (1,3), (2,3), (2,2,3), (2,3,3), (1,3,3), (1,2,3), and (2,3,3,3) are covered; no general weighted conclusion is inferred.",
                    "Two independent finite-word implementations; exact equations, group actions, Burnside values, stabilizers, block witnesses, and recursive atomic comparisons.",
                ),
                (
                    "R026",
                    "Uniform minimal classification for profile (1,1,r)",
                    "For every r>=2, minimal profile (1,1,r) strict classes are (B,chi_L,chi_R,[tau] in actual nonunital HH^(r+1))/(Aut(B) x k-times), with dz=tau+a z+(-1)^(r+1) z c. For r>=3 every differential is automatically minimal.",
                    "proved",
                    5,
                    5,
                    "Arbitrary field; strict degree-preserving unital DG isomorphisms. Equivalently, minimal uncurved nonunital graded A-infinity objects of graded dimension 2t^0+t^(1-r); degree forces all isomorphisms to have only F_1 and F_r.",
                    "Complete signed word calculation and triangular automorphism theorem; integral verifier passes for r=2..8 in CodexAIGC.profile_11r_framework.",
                ),
                (
                    "R027",
                    "Exact F7 weighted orbit census",
                    "For F7 and profile (1,1,2), there are 9857281 square-zero differentials and 3003 strict classes: 9050545/3001 minimal and 806736/2 nonminimal.",
                    "verified",
                    5,
                    5,
                    "F7; connected cochain tensor DG algebra; strict degree-preserving isomorphisms. The minimal legal locus is classified blockwise rather than by storing all raw orbit closures.",
                    "All 7^8 based products, eight algebra blocks, two independent HH3/Burnside audits, zero-block Burnside 35985600/12096=2975.",
                ),
                (
                    "R028",
                    "Exact F2 profile (1,1,3) classification and coproduct census",
                    "For F2 and profile (1,1,3), there are 70432 square-zero differentials and 11098 strict classes controlled by actual nonunital HH4. Exactly 16 classes are coproduct-decomposable and 11082 indecomposable.",
                    "verified",
                    5,
                    5,
                    "F2; strict degree-preserving DG isomorphisms. Atomic uniqueness and zero cancellation-counterexample claims are restricted to the explicit proper-profile and 17-map window.",
                    "Two independent exact implementations; 62 natural slots/56 nonzero formulas; Burnside 17046528; all valid states, group elements, and 2359296 group-law pairs checked.",
                ),
                (
                    "R029",
                    "Lean certificate for all 53 coefficient slots",
                    "A sparse noncommutative free-word differentiator derives all 24+29 displayed F2 coefficients, proves the 12/29 bases exhaust the actual d^2 supports, and proves generator-square-zero iff all 53 slots vanish.",
                    "verified",
                    5,
                    5,
                    "Finite free-word coordinate model through weights 3 and 4; no abstract unbounded tensor-algebra universal-property or DG-category packaging.",
                    "CodexAIGC.Full53CoefficientSlots.lean compiles with Lean 4.31.0, no Mathlib, sorry, admit, or axioms.",
                ),
                (
                    "R030",
                    "All-finite-field class-count formula for profile (1,1,2)",
                    "For every finite field F_q, the number of strict classes is N(q)+28, where N(q)=q^4+q^3+4q^2+3q+6 in characteristic 2, q^4+q^3+4q^2+4q+6 in characteristic 3, and q^4+q^3+4q^2+4q+7 otherwise.",
                    "proved",
                    5,
                    5,
                    "All finite fields, q a prime power; this is a class count, not an explicit separating-invariant normal-form list over infinite fields.",
                    "Four-conjugacy-type tensor Burnside proof; 17 integral bar Smith certificates; separability; genuine GF(4), GF(8), GF(9) audits; direct q=2,3,5,7,11,13 zero-block checks.",
                ),
                (
                    "R031",
                    "Lean propagation of generator-square-zero to the full F2 free algebra",
                    "In the concrete sparse noncommutative F2 tensor algebra, square-zero on the generators implies square-zero on every word and every finite sparse polynomial; hence the 53 slots control the entire algebra.",
                    "verified",
                    5,
                    5,
                    "Lean 4.31.0; arbitrary word length and arbitrary finite polynomial support over F2. This does not yet package arbitrary base rings, formal series, quotient algebras, or the ambient DG category.",
                    "CodexAIGC.GeneratorSquareZeroExtension.lean compiles without Mathlib, sorry, admit, or axioms; the coefficientwise append identity cancels both cross terms and supports word/polynomial induction.",
                ),
                (
                    "R032",
                    "All-finite-field class-count formula for profile (1,1,3)",
                    "For every finite field F_q, the number of strict profile-(1,1,3) classes is N0^(4)(q)+26, where N0^(4) is an explicit degree-12 PORC polynomial with four branches q mod 6 equal to 2, 4, 1, or 3/5.",
                    "proved",
                    5,
                    5,
                    "All finite fields, q a prime power; strict degree-preserving DG isomorphism. This is a class-count theorem and does not assert coproduct cancellation beyond the completed F2 window.",
                    "Four GL2 rational conjugacy types; J2 tensor-fourth Smith factors; 17 integral HH4 Smith records; separability; elementwise 16x16 checks for q=2,3,4,5,7,8,9 with genuine GF(4), GF(8), GF(9) arithmetic.",
                ),
                (
                    "R033",
                    "Affine-four-space geometric quotient on the infinite-field zero block",
                    "In the zero-product minimal block of profile (1,1,2), the dense rank-two stratum det(W_tau)!=0 has geometric quotient A4 over every field, with complete invariant N_tau=det(W_tau)(W_tau^-1)^tensor3 tau. In characteristic not 3, the generic rank-one E*K!=0 locus also has explicit regular local normal forms and transition functions.",
                    "proved",
                    5,
                    5,
                    "Arbitrary fields and strict DG isomorphism on the stated zero-product strata. The boundaries open at R033 were later completed by R035, R036, R038, R040, and R041.",
                    "Regular product decomposition Omega ~= W^-1(I) x GL2; full F2/F3 rank-two orbit checks; symbolic rank-one stabilizer and overlap identities; two independent read-only audits; later boundary completions explicitly linked.",
                ),
                (
                    "R034",
                    "Second-Veronese correction to arXiv:1711.01156v1",
                    "For the nontrivial DG polynomial normal form d(x_i)=x_1*x_i, the correct cohomology is the second Veronese k[x_2,...,x_n]^(2), not a free polynomial algebra for n>=3. Formality survives, but n>=3 is not homologically smooth; Gorenstein holds exactly for n=1, n=2, or odd n.",
                    "proved",
                    5,
                    5,
                    "The correction concerns arXiv:1711.01156v1. Theorems 3.1/4.1 and Corollaries 4.2/4.3 survive; Proposition 5.1 and Corollary 6.3 fail in the stated higher-rank range. Theorems 6.2/6.4 remain bounded conditional statements.",
                    "All-characteristic monomial differential proof; explicit n=3 relation; 198 finite matrix checks over F2/F3/F5; singularity and canonical-module argument; full 20/20-page audit and independent verifier package.",
                ),
                (
                    "R035",
                    "Complete rank-one zero-block boundary in characteristic not three",
                    "Over every field of characteristic not three, the entire rank-one zero-product block has explicit strict k-rational normal forms on two row charts. The degenerate parameters are square classes and, in characteristic two, additive cosets k/{u^2+Bu}; the closure of K=0 in characteristic two is AE+BC=0.",
                    "proved",
                    5,
                    5,
                    "Zero-product minimal profile (1,1,2); strict k-rational DG isomorphism. Coarse quotients, reduced orbit fibers, scheme-theoretic fibers, and stabilizer group schemes are explicitly distinguished.",
                    "Parabolic normalization, scheme-fiber correction, chart gluing, independent saturation, and complete F2/F5 orbit fibers in CodexAIGC.infinite_zero_rank1_boundary.",
                ),
                (
                    "R036",
                    "Complete characteristic-three rank-one zero-block classification",
                    "Over every characteristic-three field, the entire rank-one zero-product block has explicit strict normal forms from an eight-coordinate affine slice, with one exceptional row direction. Over F_(3^m) the rank-one orbit count is q(q+2)^2.",
                    "proved",
                    5,
                    5,
                    "Arbitrary characteristic-three fields; zero-product minimal profile (1,1,2); strict k-rational DG isomorphism. The executable certificate is a complete F3 regression, while the arbitrary-field theorem is proved by displayed normalizations.",
                    "Complete F3 tensor/action enumeration, independent GF9 check, stabilizers, and chart transitions in CodexAIGC.char3_rank1_boundary.",
                ),
                (
                    "R037",
                    "Rank-zero zero-block classification by cubic-algebra and divided-cubic data",
                    "The rank-zero zero-product block is Gamma^3(V). For char(k)!=3, its strict orbits are naturally three-dimensional commutative unital k-algebras by the twisted Delone--Faddeev correspondence. Perfect characteristic-three fields have 4+|k^times/(k^times)^2| divided-cubic orbits. The imperfect-characteristic-three strict table was open at R037 and was subsequently closed by R041.",
                    "proved",
                    5,
                    5,
                    "R037 itself proves the displayed original boundaries. R040 and R041 subsequently complete the strict rank-zero orbit tables; quotient-stack stabilizer group schemes remain separate.",
                    "Split action convention, cubic-algebra stabilizers, algebraically closed four-orbit chain, etale cubic layer, perfect-characteristic-three normal forms, exact F3/F9 checks, and version-pinned primary-source audit; later strict-orbit completions in CodexAIGC.arbitrary_char2_rankzero and CodexAIGC.imperfect_char3_rankzero.",
                ),
                (
                    "R038",
                    "Arbitrary-field strict rational classification of all nonzero minimal blocks",
                    "Over an arbitrary field, all nonzero minimal (1,1,2) blocks have 25+#QExt_2(k) strict k-rational classes: six fixed blocks contribute 5,2,4,4,5,5, and each quadratic field extension contributes one. Exactly 13+#QExt_2(k) are coproduct-decomposable and 12 are indecomposable.",
                    "proved",
                    5,
                    5,
                    "Strict k-rational orbit sets and stabilizer subgroups inside Aut(B)(k) x k^times. Full characteristic-two Aut/character schemes, quotient stacks, nonreduced moduli, and derived enhancements are not classified.",
                    "Bar-HH3 weights, inseparable unit-insertion contraction, characteristic-two scheme warning, finite-prime audits, and coproduct support proof in CodexAIGC.infinite_nonzero_blocks.",
                ),
                (
                    "R039",
                    "Arbitrary-field coproduct decomposition formula for profile (1,1,2)",
                    "Let Z(k) be the strict zero-product tensor orbit set. For every field, the full profile has #Z(k)+27+#QExt_2(k) classes, of which 17+#QExt_2(k) are coproduct-decomposable and #Z(k)+10 are indecomposable. A zero-block tensor decomposes if and only if it is zero or a nonzero pure cube.",
                    "proved",
                    5,
                    5,
                    "Arbitrary fields and strict DG isomorphism. These are disjoint-set/cardinality formulas; no weighted cancellation or Krull--Schmidt theorem is asserted.",
                    "Corrected free-word factor proof in CodexAIGC.zero_block_coproduct_boundary; nonzero support theorem in CodexAIGC.infinite_nonzero_blocks; both arbitrary-field nonminimal forms from CodexAIGC.general_field_112 split; finite fields have exactly 18 decomposable classes; independently checked against the complete F2 factorization census.",
                ),
                (
                    "R040",
                    "Complete rank-zero strict orbit table in characteristic different from three",
                    "Over every field of characteristic different from three, the rank-zero zero-product block has six disjoint strict k-rational families: four fixed cubic algebras, k x L for each quadratic field extension L/k, and each cubic field extension E/k. Its orbit cardinal is 4+#QExt_2(k)+#FExt_3(k).",
                    "proved",
                    5,
                    5,
                    "Strict k-point orbits for the twisted binary-cubic action. Inertia group schemes, quotient stacks, geometric orbits, and affine GIT points are not identified with the displayed set.",
                    "Explicit Delone--Faddeev multiplication tables, arbitrary imperfect-characteristic-two algebra classification, F2 table census, executable certificate, and independent P0-P3 audit in CodexAIGC.arbitrary_char2_rankzero.",
                ),
                (
                    "R041",
                    "Complete rank-zero strict orbit table over characteristic-three fields",
                    "For every characteristic-three field k, with K=k^3, the rank-zero strict orbit set is four fixed classes, k^times/(k^times)^2, and a copy of k^2 for every embedded degree-three intermediate field K subset L subset k.",
                    "proved",
                    5,
                    5,
                    "Strict k-point orbits. The last stratum is indexed by actual embedded intermediate fields, not abstract isomorphism classes. Stabilizer group schemes and quotient-stack fibers are not classified by this parameter set.",
                    "Frobenius-twisted PGL2(K) transporter theorem, rational/nonrational fiber normal forms, F3 and function-field regressions, P3 repair, final manifest SHA256 7a34d4360dd81b18bcf8411bcfd03e6807d3840574eb5737cee9f5823795f35f.",
                ),
                (
                    "R042",
                    "Linearizable cancellation and separated-support Krull--Schmidt",
                    "Linearizable strict tensor-DG isoclasses form a free commutative coproduct submonoid on sphere and adjacent disk blocks, hence are cancellative over every field. If (S union (S+1)) is disjoint from all word weights of length at least two, every object supported in S has ambient Krull--Schmidt uniqueness and cancellation; this includes all supports in [m,2m-2], m>=2.",
                    "proved",
                    5,
                    4,
                    "The submonoid theorem quantifies over linearizable operands. Ambient factor closure is asserted only under separated support. General weighted cancellation remains open; the first nonlinear boundary example is not a counterexample.",
                    "Q(B*_k C)=Q(B) direct-sum Q(C), finite-complex sphere/disk decomposition, separated-support proof, dual PASS regressions 499/207/61 and 318/443/0, and independent P0-P3 audit in CodexAIGC.weighted_linearizable_cancellation.",
                ),
                (
                    "R043",
                    "Complete strict (1,1,2) parameter classification over every field",
                    "Combining the two nonminimal forms, the rank-two and rank-one zero-block atlases, the complete characteristic-not-three and characteristic-three rank-zero tables, and all nonzero minimal blocks gives a complete strict k-rational parameter classification of profile (1,1,2) over every field.",
                    "proved",
                    5,
                    5,
                    "Strict degree-preserving DG isomorphism and k-point orbit sets. Quotient-stack stabilizer group schemes remain separate moduli data.",
                    "Exhaustive invariant-stratum assembly from R013/R033/R035/R036/R038/R040/R041.",
                ),
                (
                    "Q002",
                    "Weighted coproduct cancellation",
                    "Determine whether arbitrary weighted tensor-DG isoclass monoids satisfy cancellation or Krull--Schmidt unique factorization outside the proved standard, linearizable, generator-separated, and complete three-layer families.",
                    "question",
                    4,
                    4,
                    "R014 solves the standard degree-one layer; R042 the linearizable submonoid; R045 every generator-separated support; R046 the full {m,2m-1,2m} family. Each ambient theorem is factor-closed and does not cancel an arbitrary outside-support common factor.",
                    "Finite F2 windows have no ambiguity or bounded collision. More general nonlinear triangular supports remain open.",
                ),
                (
                    "Q003",
                    "Package the Lean tensor-algebra and orbit theorems",
                    "Construct a quotient tensor-algebra object with its categorical universal property, formalize graded DG morphisms and ambient conjugation, integrate with a standard ring hierarchy and full integer grading, and add the finite 80-orbit certificate. The arbitrary-coefficient finite sparse Koszul derivation and square-zero propagation are complete by R050.",
                    "question",
                    4,
                    5,
                    "R050 uses explicit CoeffRing hypotheses, Bool parity or natParity, and coefficientwise semantics on finite sparse lists; it does not construct the quotient tensor algebra or DG category.",
                    "R044 supplies the F2 arbitrary-letter theorem and exact specialization; R050 supplies arbitrary-coefficient Koszul signs in the raw sparse model. Quotient, categorical, ambient-action, and orbit packaging remain open.",
                ),
                (
                    "Q004",
                    "Imperfect small-characteristic rank-zero strict orbits and inertia",
                    "The strict k-point rank-zero orbit classification and the corrected effective, translation-rigidified, and full-DG stabilizer group schemes at every displayed characteristic-two and characteristic-three strict normal form are complete.",
                    "verified",
                    4,
                    5,
                    "R040/R041 give strict orbit sets. R052 restores quadratic translations, retains the effective H tables from historical R047, and gives the correct full inertia. Remaining global quotient geometry is separated as Q005.",
                    "R052 is the current full-group source; R047 is retained only for its effective inertia tables and translation-rigidified G0 split.",
                ),
            ],
        )
        connection.execute(
            """
            UPDATE results
            SET status='verified',
                statement='The exact census has 1096 square-zero derivations and 80 DG-isomorphism classes; the structural organization into rank strata, Hochschild blocks, explicit boundary geometry, and coproduct decomposition is complete within the frozen (1,1,2) scope.',
                evidence='R004 gives two exhaustive implementations and Burnside sum 7680; R010 resolves all 78 minimal F2 classes; R035--R043 complete the zero-block boundary, nonzero blocks, coproduct split, and arbitrary-field strict parameter assembly.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='Q001'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET statement='Minimal (1,1,2) objects over F2 are classified by a two-dimensional associative nonunital algebra B, an ordered pair of multiplicative characters, and a class in the explicitly defined actual bar cohomology HH^3_nu(B, _chiL F2_chiR), modulo isomorphism.',
                evidence='Direct tensor-word calculation; normalized external-unitization comparison; exact F2 table; clean Rethlas verifier run 20260825T162539Z_903cce37a123 returned correct.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R006'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET title='Exact nonunital Hochschild and restricted A-infinity convention',
                statement='The minimal cubic complex is C^n_nu=Hom(B^tensor n,_chiL k_chiR). It is the normalized Hochschild complex of the external unitization B^+=k direct-sum B and computes Ext over (B^+)^e, not an unspecified Ext over a nonunital B^e. The marked split three-dimensional extension must retain the supported m3 class.',
                status='proved',
                importance=5,
                relevance=5,
                assumptions='Possibly nonunital B; zero characters allowed; the A-infinity statement fixes graded dimension 2t^0+t^-1 and the minimal uncurved nonunital category, in which degree forces all isomorphisms to have only F_1,F_2.',
                evidence='Explicit cochain comparison, contravariant basis-change calculation, zero-algebra counterexample, and direct Stasheff support check.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R017'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET title='Imperfect small-characteristic rank-zero strict orbits and inertia',
                statement='The strict k-point rank-zero orbit classification and the corrected effective, translation-rigidified, and full-DG stabilizer group schemes at every displayed characteristic-two and characteristic-three strict normal form are complete.',
                status='verified',
                assumptions='R040/R041 give strict orbit sets. R052 restores quadratic translations, retains the effective H tables from historical R047, and gives the correct full inertia. Remaining global quotient geometry is separated as Q005.',
                evidence='R052 is the current full-group source; R047 is retained only for its effective inertia tables and translation-rigidified G0 split.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='Q004'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET statement='Determine whether arbitrary weighted tensor-DG isoclass monoids satisfy cancellation or Krull--Schmidt unique factorization outside the proved standard, linearizable, generator-separated, and complete three-layer families.',
                status='question',
                assumptions='R014 solves the standard degree-one layer; R042 the linearizable submonoid; R045 every generator-separated support; R046 the full {m,2m-1,2m} family. Each ambient theorem is factor-closed and does not cancel an arbitrary outside-support common factor.',
                evidence='Finite F2 windows have no ambiguity or bounded collision. More general nonlinear triangular supports remain open.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='Q002'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET title='Complete rank-zero strict orbit table in characteristic different from three',
                statement='Over every field of characteristic different from three, the rank-zero zero-product block has six disjoint strict k-rational families: four fixed cubic algebras, k x L for each quadratic field extension L/k, and each cubic field extension E/k. Its orbit cardinal is 4+#QExt_2(k)+#FExt_3(k).',
                status='proved',
                importance=5,
                relevance=5,
                assumptions='Strict k-point orbits for the twisted binary-cubic action. Inertia group schemes, quotient stacks, geometric orbits, and affine GIT points are not identified with the displayed set.',
                evidence='Explicit Delone--Faddeev multiplication tables, arbitrary imperfect-characteristic-two algebra classification, F2 table census, executable certificate, and independent P0-P3 audit in CodexAIGC.arbitrary_char2_rankzero.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R040'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET title='Complete rank-zero strict orbit table over characteristic-three fields',
                statement='For every characteristic-three field k, with K=k^3, the rank-zero strict orbit set is four fixed classes, k^times/(k^times)^2, and a copy of k^2 for every embedded degree-three intermediate field K subset L subset k.',
                status='proved',
                importance=5,
                relevance=5,
                assumptions='Strict k-point orbits. The last stratum is indexed by actual embedded intermediate fields, not abstract isomorphism classes. Stabilizer group schemes and quotient-stack fibers are not classified by this parameter set.',
                evidence='Frobenius-twisted PGL2(K) transporter theorem, rational/nonrational fiber normal forms, F3 and function-field regressions, P3 repair, final manifest SHA256 7a34d4360dd81b18bcf8411bcfd03e6807d3840574eb5737cee9f5823795f35f.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R041'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET title='Linearizable cancellation and separated-support Krull--Schmidt',
                statement='Linearizable strict tensor-DG isoclasses form a free commutative coproduct submonoid on sphere and adjacent disk blocks, hence are cancellative over every field. If (S union (S+1)) is disjoint from all word weights of length at least two, every object supported in S has ambient Krull--Schmidt uniqueness and cancellation; this includes all supports in [m,2m-2], m>=2.',
                status='proved',
                importance=5,
                relevance=4,
                assumptions='The submonoid theorem quantifies over linearizable operands. Ambient factor closure is asserted only under separated support. General weighted cancellation remains open; the first nonlinear boundary example is not a counterexample.',
                evidence='Q(B*_k C)=Q(B) direct-sum Q(C), finite-complex sphere/disk decomposition, separated-support proof, dual PASS regressions 499/207/61 and 318/443/0, and independent P0-P3 audit in CodexAIGC.weighted_linearizable_cancellation.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R042'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET title='Complete strict (1,1,2) parameter classification over every field',
                statement='Combining the two nonminimal forms, the rank-two and rank-one zero-block atlases, the complete characteristic-not-three and characteristic-three rank-zero tables, and all nonzero minimal blocks gives a complete strict k-rational parameter classification of profile (1,1,2) over every field.',
                status='proved',
                importance=5,
                relevance=5,
                assumptions='Strict degree-preserving DG isomorphism and k-point orbit sets. Quotient-stack stabilizer group schemes remain separate moduli data.',
                evidence='Exhaustive invariant-stratum assembly from R013/R033/R035/R036/R038/R040/R041.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R043'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET statement='In the zero-product minimal block of profile (1,1,2), the dense rank-two stratum det(W_tau)!=0 has geometric quotient A4 over every field, with complete invariant N_tau=det(W_tau)(W_tau^-1)^tensor3 tau. In characteristic not 3, the generic rank-one E*K!=0 locus also has explicit regular local normal forms and transition functions.',
                status='proved',
                assumptions='Arbitrary fields and strict DG isomorphism on the stated zero-product strata. The boundaries open at R033 were later completed by R035, R036, R038, R040, and R041.',
                evidence='Regular product decomposition Omega ~= W^-1(I) x GL2; full F2/F3 rank-two orbit checks; symbolic rank-one stabilizer and overlap identities; two independent read-only audits; later boundary completions explicitly linked.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R033'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET statement='The rank-zero zero-product block is Gamma^3(V). For char(k)!=3, its strict orbits are naturally three-dimensional commutative unital k-algebras by the twisted Delone--Faddeev correspondence. Perfect characteristic-three fields have 4+|k^times/(k^times)^2| divided-cubic orbits. The imperfect-characteristic-three strict table was open at R037 and was subsequently closed by R041.',
                status='proved',
                assumptions='R037 itself proves the displayed original boundaries. R040 and R041 subsequently complete the strict rank-zero orbit tables; quotient-stack stabilizer group schemes remain separate.',
                evidence='Split action convention, cubic-algebra stabilizers, algebraically closed four-orbit chain, etale cubic layer, perfect-characteristic-three normal forms, exact F3/F9 checks, and version-pinned primary-source audit; later strict-orbit completions in CodexAIGC.arbitrary_char2_rankzero and CodexAIGC.imperfect_char3_rankzero.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R037'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET evidence='Corrected free-word factor proof in CodexAIGC.zero_block_coproduct_boundary; nonzero support theorem in CodexAIGC.infinite_nonzero_blocks; both arbitrary-field nonminimal forms from CodexAIGC.general_field_112 split; finite fields have exactly 18 decomposable classes; independently checked against the complete F2 factorization census.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='R039'
            """
        )
        connection.execute(
            """
            UPDATE results
            SET title='Package the Lean tensor-algebra and orbit theorems',
                statement='Construct a quotient tensor-algebra object with its categorical universal property, formalize graded DG morphisms and ambient conjugation, integrate with a standard ring hierarchy and full integer grading, and add the finite 80-orbit certificate. The arbitrary-coefficient finite sparse Koszul derivation and square-zero propagation are complete by R050.',
                assumptions='R050 uses explicit CoeffRing hypotheses, Bool parity or natParity, and coefficientwise semantics on finite sparse lists; it does not construct the quotient tensor algebra or DG category.',
                evidence='R044 supplies the F2 arbitrary-letter theorem and exact specialization; R050 supplies arbitrary-coefficient Koszul signs in the raw sparse model. Quotient, categorical, ambient-action, and orbit packaging remain open.',
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id='Q003'
            """
        )
        session7_new_results = [
            (
                "R044",
                "Abstract arbitrary-letter F2 derivation extension in Lean",
                "For an arbitrary letter type and arbitrary finite sparse F2 generator map, the recursively extended word and polynomial differential exists uniquely, satisfies coefficientwise Leibniz and the second-Leibniz identity, and is square-zero on every word and finite sparse polynomial whenever it is square-zero on generators. The frozen three-letter 53-slot construction is an exact specialization.",
                "verified",
                5,
                5,
                "Characteristic two with Bool/XOR coefficients and finite sparse word lists. No arbitrary-ring Koszul signs, quotient tensor-algebra universal property, formal series, DG category, or 80-orbit theorem.",
                "Lean 4.31.0 compilation of CodexAIGC.AbstractF2FreeDerivation.lean and its specialization bridge; no sorry, admit, custom axiom, unsafe, or opaque; independent P0-P3 audit green.",
            ),
            (
                "R045",
                "Generator-separated ambient Krull--Schmidt and cancellation",
                "If a finite positive support S satisfies S intersect Sigma_{>=2}(S)=empty, the factor-closed submonoid of finite-generator tensor DG algebras supported in S has ambient strict coproduct Krull--Schmidt uniqueness and cancellation over every field. This covers every support in [m,2m-1], m>=2, including nonlinear non-linearizable objects dz=x^2.",
                "proved",
                5,
                4,
                "Cancellation compares A,B,C inside the S-supported submonoid. Ambient means an S-supported object may be decomposed in the whole weighted category and every factor is proved to return to the family; no arbitrary outside-support common factor is claimed cancellable.",
                "Finite colored multioperator duality, partial-operator ring with weight projections, local-centroid/Fitting matching by canonical projections, ambient factor heredity, two PASS finite regressions, and independent P0-P3 audit in CodexAIGC.weighted_cancellation_frontier2.",
            ),
            (
                "R046",
                "Full three-layer ambient Krull--Schmidt and cancellation",
                "For every field and m>=3, the factor-closed submonoid supported in {m,2m-1,2m} has ambient Krull--Schmidt and cancellation. Every object dZ=L+q is completely classified by [(X,ker L,q restricted to ker L)], rank L, and dim coker L; triangular elimination splits off disk and top-sphere factors.",
                "proved",
                5,
                4,
                "Cancellation compares operands inside the stated support family; ambient factorizations are tested in the whole weighted category. Strict degree-preserving DG isomorphism, not quasi-isomorphism.",
                "Exact full triangular action and elimination; canonical reduced/disk/sphere decomposition; F2 stress test gives 25 profiles, 1526 differentials, 96 orbits, 241 stabilization maps, zero ambiguities/collisions; independent P0-P3 audit green.",
            ),
            (
                "R047",
                "Historical small-characteristic rank-zero inertia result; full-DG group layer superseded",
                "R047's characteristic-two and characteristic-three effective H-stabilizer equations and group-scheme tables remain valid, and its central K split is valid for the translation-rigidified linear group G0. Its former identification of G0 with the full DG automorphism group, its product full-stabilizer formula, and its product formula for the full quotient stack are superseded by R052.",
                "superseded",
                5,
                5,
                "Historical record. Use R047 only for the retained effective H-inertia tables and the G0 linear rigidification. Do not cite its former full-DG central/product statement.",
                "The v2 repair in CodexAIGC.smallchar_rankzero_inertia restores T2=G_a^4, records K-weight -1, N=T2 semidirect K, and the relative B(N)-gerbe. The former theorem SHA256 was 41dbae52dd6a7424dad323a512e038d41cb1fe11f3331bbd93e298bceffc3239.",
            ),
            (
                "Q005",
                "Full rank-zero quotient stack and coarse moduli",
                "Complete the remaining global rank-zero moduli problems beyond R052/R053: decide whether an unrestricted non-locally-separated coarse target exists, construct the best adequate/good gluing across unstable strata, classify the imperfect-characteristic-three nonrational stabilizer-gerbe descent forms, and relate quotient-stack strata functorially to DG coproduct decomposition.",
                "question",
                4,
                5,
                "R052 gives the correct H/G0/Gtilde group layers and relative B(N)-gerbe. R053 proves the affine and semistable good/adequate boundaries, all affine and projective invariants, and nonexistence of locally separated coarse spaces. Strict k-orbits remain complete by R040/R041.",
                "Open only for unrestricted non-locally-separated coarse targets, unstable gluing, nonrational characteristic-three gerbe descent, and coproduct compatibility; four primary papers are fully read in CodexAIGC.q005_affine_moduli.",
            ),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO results
                (result_id, title, statement, status, importance, relevance,
                 assumptions, evidence)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            session7_new_results,
        )
        session7_result_refresh = session7_new_results + [
            (
                "Q002",
                "Weighted coproduct cancellation",
                "Determine whether arbitrary weighted tensor-DG isoclass monoids satisfy cancellation or Krull--Schmidt unique factorization outside the proved standard, linearizable, generator-separated, and complete three-layer families.",
                "question",
                4,
                4,
                "R014 solves the standard degree-one layer; R042 the linearizable submonoid; R045 every generator-separated support; R046 the full {m,2m-1,2m} family. Each ambient theorem is factor-closed and does not cancel an arbitrary outside-support common factor.",
                "Finite F2 windows have no ambiguity or bounded collision. More general nonlinear triangular supports remain open.",
            ),
            (
                "Q003",
                "Package the Lean tensor-algebra and orbit theorems",
                "Construct a quotient tensor-algebra object with its categorical universal property, formalize graded DG morphisms and ambient conjugation, integrate with a standard ring hierarchy and full integer grading, and add the finite 80-orbit certificate. The arbitrary-coefficient finite sparse Koszul derivation and square-zero propagation are complete by R050.",
                "question",
                4,
                5,
                "R050 uses explicit CoeffRing hypotheses, Bool parity or natParity, and coefficientwise semantics on finite sparse lists; it does not construct the quotient tensor algebra or DG category.",
                "R044 supplies the F2 arbitrary-letter theorem and exact specialization; R050 supplies arbitrary-coefficient Koszul signs in the raw sparse model. Quotient, categorical, ambient-action, and orbit packaging remain open.",
            ),
            (
                "Q004",
                "Imperfect small-characteristic rank-zero strict orbits and inertia",
                "The strict k-point rank-zero orbit classification and the corrected effective, translation-rigidified, and full-DG stabilizer group schemes at every displayed characteristic-two and characteristic-three strict normal form are complete.",
                "verified",
                4,
                5,
                "R040/R041 give strict orbit sets. R052 restores quadratic translations, retains the effective H tables from historical R047, and gives the correct full inertia. Remaining global quotient geometry is separated as Q005.",
                "R052 is the current full-group source; R047 is retained only for its effective inertia tables and translation-rigidified G0 split.",
            ),
        ]
        connection.executemany(
            """
            UPDATE results
            SET title=?,
                statement=?,
                status=?,
                importance=?,
                relevance=?,
                assumptions=?,
                evidence=?,
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id=?
            """,
            [
                (
                    title,
                    statement,
                    status,
                    importance,
                    relevance,
                    assumptions,
                    evidence,
                    result_id,
                )
                for (
                    result_id,
                    title,
                    statement,
                    status,
                    importance,
                    relevance,
                    assumptions,
                    evidence,
                ) in session7_result_refresh
            ],
        )
        connection.executemany(
            """
            INSERT OR IGNORE INTO dependencies
                (source_result_id, target_result_id, relation)
            VALUES (?, ?, ?)
            """,
            [
                ("R001", "R004", "parameter-space prerequisite"),
                ("R002", "R004", "orbit-action prerequisite"),
                ("R003", "R006", "associative-algebra dictionary reused"),
                ("R003", "R007", "formalized counterexample instance"),
                ("R004", "R009", "independently audited by"),
                ("R004", "R010", "minimal orbit subset refined by"),
                ("R005", "R012", "normalized coefficient theorem formalized by"),
                ("R005", "R013", "generalized from F2 to arbitrary fields"),
                ("R006", "R010", "explicit finite table realization"),
                ("R006", "R013", "signed and scaled general-field extension"),
                ("R003", "R011", "Section 4 representatives reduced against corrected dictionary"),
                ("R003", "R014", "finite-dual input"),
                ("R008", "R014", "coproduct input"),
                ("R004", "R015", "target orbit set"),
                ("R008", "R015", "block-sum operation"),
                ("R003", "R016", "Rethlas verification target"),
                ("R004", "R016", "Rethlas verification target"),
                ("R005", "R016", "Rethlas verification target"),
                ("R008", "R016", "Rethlas verification target"),
                ("R006", "R017", "cohomology convention refined by"),
                ("R013", "R017", "general-field basis-change convention refined by"),
                ("R013", "R018", "general-field classification input"),
                ("R017", "R018", "actual cohomology convention used by"),
                ("R006", "R019", "clean Rethlas verification target"),
                ("R010", "R019", "finite block table independently reproduced by"),
                ("R017", "R019", "cohomology convention audited by"),
                ("R008", "R020", "coproduct operation used by"),
                ("R015", "R020", "finite-profile search extended by"),
                ("R020", "Q002", "bounded negative counterexample search informs"),
                ("R013", "R021", "general-field strict-isomorphism input generalized by"),
                ("R021", "R024", "finite-field orbit framework instantiated by"),
                ("R005", "R022", "normalization step formalized by"),
                ("R012", "R022", "complementary rank-one finite gate"),
                ("R022", "Q003", "finite-coordinate prerequisite completed for"),
                ("R018", "R024", "finite-field census extended by"),
                ("R008", "R025", "coproduct operation used by"),
                ("R020", "R025", "finite-profile search extended by"),
                ("R025", "Q002", "bounded negative counterexample search informs"),
                ("R013", "R026", "signed general-field theorem generalized in profile degree"),
                ("R017", "R026", "actual nonunital cohomology convention used by"),
                ("R021", "R026", "triangular weighted orbit framework specialized by"),
                ("R013", "R027", "rank-one and minimal structure input"),
                ("R024", "R027", "finite-field census extended by"),
                ("R026", "R028", "HH degree-shift classification instantiated by"),
                ("R021", "R028", "finite weighted orbit framework instantiated by"),
                ("R008", "R028", "coproduct operation used by"),
                ("R028", "Q002", "bounded negative counterexample search informs"),
                ("R004", "R029", "53-slot finite theorem formalizes equations for"),
                ("R029", "Q003", "coefficient theorem completed for"),
                ("R029", "R031", "generator-square-zero hypothesis propagated by"),
                ("R031", "Q003", "concrete full-algebra prerequisite completed for"),
                ("R006", "R030", "minimal Hochschild structure input"),
                ("R013", "R030", "two nonminimal arbitrary-field classes input"),
                ("R027", "R030", "finite-field formula independently instantiated by"),
                ("R030", "Q004", "finite-field count portion completed for"),
                ("R026", "R032", "HH degree-four structure theorem instantiated by"),
                ("R028", "R032", "F2 exact census independently recovered by"),
                ("R030", "R032", "tensor Burnside strategy generalized by"),
                ("R030", "R033", "finite-field zero-block count refined geometrically by"),
                ("R033", "Q004", "rank-two and generic rank-one portions completed for"),
                ("R023", "R034", "rank-one Calabi-Yau boundary cross-checked by"),
                ("R033", "R035", "generic rank-one atlas completed at its degenerate boundary by"),
                ("R033", "R036", "rank-one geometry extended to characteristic three by"),
                ("R033", "R037", "rank-zero complement refined by"),
                ("R013", "R038", "minimal Hochschild block framework instantiated over arbitrary fields by"),
                ("R030", "R038", "finite-field nonzero-block contribution generalized by"),
                ("R035", "Q004", "characteristic-not-three rank-one boundary completed for"),
                ("R036", "Q004", "characteristic-three rank-one boundary completed for"),
                ("R037", "Q004", "rank-zero reduction at R037 later completed by R040/R041 for"),
                ("R038", "Q004", "nonzero-block strict rational portion completed for"),
                ("R008", "R039", "coproduct block-sum operation used by"),
                ("R013", "R039", "two nonminimal normal forms used by"),
                ("R038", "R039", "nonzero-block decomposition counts used by"),
                ("R015", "R039", "F2 full-profile specialization independently recovered by"),
                ("R030", "R039", "all-finite-field class counts refined by"),
                ("R039", "Q002", "arbitrary-field target-profile decomposition informs"),
                ("R037", "R040", "characteristic-not-three cubic-algebra reduction completed explicitly by"),
                ("R037", "R041", "characteristic-three Frobenius reduction completed explicitly by"),
                ("R040", "Q004", "imperfect-characteristic-two strict orbit question completed by"),
                ("R041", "Q004", "imperfect-characteristic-three strict orbit question completed by"),
                ("R008", "R042", "coproduct and indecomposable-quotient operation used by"),
                ("R021", "R042", "weighted tensor-DG framework specialized by"),
                ("R042", "Q002", "linearizable and separated-support infinite families solved within"),
                ("R013", "R043", "nonminimal stratum supplied to"),
                ("R033", "R043", "rank-two zero-block stratum supplied to"),
                ("R035", "R043", "characteristic-not-three rank-one stratum supplied to"),
                ("R036", "R043", "characteristic-three rank-one stratum supplied to"),
                ("R038", "R043", "nonzero minimal strata supplied to"),
                ("R040", "R043", "characteristic-not-three rank-zero stratum supplied to"),
                ("R041", "R043", "characteristic-three rank-zero stratum supplied to"),
                ("R029", "R044", "finite 53-slot generator theorem specialized through"),
                ("R031", "R044", "concrete word and polynomial propagation generalized by"),
                ("R044", "Q003", "arbitrary-letter F2 derivation portion completed for"),
                ("R008", "R045", "coproduct and indecomposable-quotient operation used by"),
                ("R021", "R045", "weighted strict-isomorphism framework specialized by"),
                ("R042", "R045", "separated-support frontier strictly enlarged by"),
                ("R045", "Q002", "generator-separated support families solved within"),
                ("R045", "R046", "reduced two-layer factor controlled by"),
                ("R021", "R046", "full triangular weighted action specialized by"),
                ("R046", "Q002", "complete three-layer family solved within"),
                ("R037", "R047", "rank-zero binary-cubic action refined scheme-theoretically by"),
                ("R040", "R047", "characteristic-two strict orbit families supplied to"),
                ("R041", "R047", "characteristic-three strict normal forms supplied to"),
                ("R047", "Q004", "historical effective-inertia record later corrected and completed by R052 for"),
                ("R047", "Q005", "historical rigidified-linear split corrected before use in"),
            ],
        )
        connection.executemany(
            """
            INSERT OR REPLACE INTO experiments
                (experiment_id, objective, convention, implementation_path, result_path, status, verification, artifact_hash, updated_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, CURRENT_TIMESTAMP)
            """,
            [
                (
                    "EXP-F2-112-MAIN",
                    "Enumerate square-zero differentials and graded-automorphism orbits.",
                    "F2; degrees (1,1,2); cochain d:+1; nonminimal allowed.",
                    "CodexAIGC.enumeration/CodexAIGC.enumerate_f2_112.py",
                    "CodexAIGC.enumeration/CodexAIGC.f2_112_orbits.json",
                    "completed",
                    "Direct checks, group closure, orbit-stabilizer, and Burnside.",
                    "2bf123c4fa5e29e2daacc63bbca6fa929ca28efe7a1de3b7f21b8c80100adbdd",
                ),
                (
                    "EXP-F2-112-INDEPENDENT",
                    "Independently reproduce the complete F2 weighted census.",
                    "F2; degrees (1,1,2); literal 2^22 scan and separate sparse d^2 engine.",
                    "CodexAIGC.enumeration_independent/CodexAIGC.enumerate_f2_112.py",
                    "CodexAIGC.enumeration_independent/CodexAIGC.summary.json",
                    "completed",
                    "Literal/pruned equality, all valid x group actions, Burnside, and all 96^3 associativity triples.",
                    "e193a954a0b2b99dd6a71111ab27be0098df8f3d1cf73fa58b1c0dada20654ed",
                ),
                (
                    "EXP-LEAN-STANDARD-COUNTEREXAMPLE",
                    "Formally check coassociativity, dual associativity, distributivity, and noncommutativity for the standard counterexample.",
                    "F2 coefficient model; explicit two-basis-element coalgebra and dual multiplication.",
                    "CodexAIGC.lean/CodexAIGC.StandardDualCounterexample.lean",
                    "CodexAIGC.lean/CodexAIGC.README.md",
                    "completed",
                    "Compiled successfully with Lean 4.31.0 and no Mathlib dependency.",
                    "a198758ff2a666c88c7aeb30b4d4e363517762003aa6a4293a4819a3e1157035",
                ),
                (
                    "EXP-RETHLAS-F2-112-AUDIT",
                    "Independently audit the F2 weighted orbit certificate using a Rethlas-generated implementation.",
                    "F2; degrees (1,1,2); independent weighted-word and group-action reconstruction.",
                    "../CodexAIGC.RethlasDGFreeClassification/agents/generation/results/CodexAIGC.dg_free_112_classification/CodexAIGC.audit_f2_112_certificate.py",
                    "CodexAIGC.enumeration/CodexAIGC.f2_112_orbits.json",
                    "completed",
                    "Local rerun: audit PASS; exact action law, orbit-stabilizer identities, and Burnside vector agree.",
                    "f55b2313bde92c4cf0afae07f7bcf0435a4c2c51475d098f80604bfd41a08527",
                ),
                (
                    "EXP-F2-112-MINIMAL-HOCHSCHILD-TABLE",
                    "Resolve all 78 minimal DG orbits into associative-algebra, ordered-character, and HH^3 data.",
                    "F2; minimal degree profile (1,1,2); quotient by Aut(B) and quadratic Hochschild coboundaries.",
                    "CodexAIGC.minimal_classification/CodexAIGC.classify_minimal_f2_112.py",
                    "CodexAIGC.minimal_classification/CodexAIGC.minimal_classification.json",
                    "completed",
                    "28 based q / 8 algebra types; all 78 theoretical orbits equal the independently frozen DG conjugacy orbits.",
                    "a52bc3bad7be6bc10f175acd8f6c1e58b5b7a78b33686a572206b538e1ab85ba",
                ),
                (
                    "EXP-PAPER-SECTION4-REDUCTION",
                    "Reduce all discrete and parameterized two-dimensional associative algebras in Section 4 of arXiv:1805.02001v1 to standard isomorphism types.",
                    "Algebraically closed field of characteristic zero; exact symbolic polynomial identities and explicit basis changes.",
                    "CodexAIGC.paper_section4_reduction/CodexAIGC.verify_section4_reduction.py",
                    "CodexAIGC.paper_section4_reduction/CodexAIGC.section4_reduction.json",
                    "completed",
                    "12 associativity checks, 12 GL2 reductions, 5 direct duplicate maps, and all 4 symbolic parameter strata passed.",
                    "9b3ffebe22c64b5c6b8fc703404db45b65cd60fe9e344a034c42f2faafd6156f",
                ),
                (
                    "EXP-LEAN-RANK-ONE-NORMAL-FORMS",
                    "Formally verify the normalized rank-one square-zero coefficient alternatives and distinguish the two resulting complexes.",
                    "F2 finite coefficient model after rank-one normalization; no claim that the ambient free DG algebra or normalization map is formalized.",
                    "CodexAIGC.lean/CodexAIGC.RankOneNormalForms.lean",
                    "CodexAIGC.lean/CodexAIGC.README.md",
                    "completed",
                    "Lean 4.31.0 compiled with no Mathlib; no sorry, admit, or axiom; all 12 word coefficients and the closed-vector obstruction are checked.",
                    "bfda7fac5e0b2ec96baedaec6335f3ef995305600bfef6ac56d0b29edcd4b948",
                ),
                (
                    "EXP-GENERAL-FIELD-112-SIGNED-AUDIT",
                    "Audit the full signed (1,1,2) equations, automorphisms, rank-one reduction, and minimal Hochschild conventions over the integers before base change to a field.",
                    "Universal integer coefficient expansion; arbitrary-field conclusions are obtained by base change, with characteristic two checked separately.",
                    "CodexAIGC.general_field_112/CodexAIGC.verify_general_field_112.py",
                    "CodexAIGC.general_field_112/CodexAIGC.verification.json",
                    "completed",
                    "PASS: 22 parameters, 53 word slots, rank-one reduction, right-character minus sign, Hochschild delta, and characteristic-two specialization.",
                    "1b71d29740cc228e57fa99b8635b48f742611d19c4343ce8bc80567539bdc615",
                ),
                (
                    "EXP-COPRODUCT-F2-FACTORIZATION",
                    "Classify coproduct-decomposable and indecomposable classes in the finite F2 (1,1,2) profile window.",
                    "F2; DG-isomorphism classes; block-sum coproduct witnesses from all proper subprofiles.",
                    "CodexAIGC.coproduct_structure/CodexAIGC.enumerate_f2_coproduct_factorizations.py",
                    "CodexAIGC.coproduct_structure/CodexAIGC.f2_coproduct_factorizations.json",
                    "completed",
                    "Check-only replay: proper-profile orbit counts 2,1,8,7; target split 18 decomposable / 62 indecomposable; 22 witnesses; zero ambiguous recursive atomic multisets.",
                    "e77e31e6f6dca4016f05f24a583dcb694d02ba1f7696e3cd3eb2eb09d84e902f",
                ),
                (
                    "EXP-RETHLAS-FULL-BLUEPRINT",
                    "Run the complete Rethlas generation-verification-repair loop on the repaired standard and weighted classification package.",
                    "Independent proof blueprint plus independent F2 auditor; the verifier must report no critical errors or gaps.",
                    "../CodexAIGC.RethlasDGFreeClassification/agents/generation/results/CodexAIGC.dg_free_112_classification/CodexAIGC.audit_f2_112_certificate.py",
                    "../CodexAIGC.RethlasDGFreeClassification/agents/generation/results/CodexAIGC.dg_free_112_classification/blueprint_verified.md",
                    "completed",
                    "First verdict wrong (one crisscross index and one proof-scope gap); repaired run 20260825T152232Z_b1e7bd14495f returned correct with zero findings. Verification JSON SHA256 950e84346a289e0e62324ff9fdf5f66c72a0c178b4098c36282ee7aaf8d99b9b.",
                    "c5a31a30287d5e791e648c3ec621c667b5bd8f845bbe6de539ec939b321cf43c",
                ),
                (
                    "EXP-RETHLAS-MINIMAL-HOCHSCHILD-CLEAN",
                    "Independently prove and enumerate the F2 minimal Hochschild classification, then enforce a zero-control-character clean verifier boundary.",
                    "F2 minimal profile (1,1,2); actual nonunital bar complex via external unitization; full GL2(F2) and quadratic-translation quotient.",
                    "../CodexAIGC.RethlasDGFreeClassification/agents/generation/results/CodexAIGC.dg_free_112_minimal_hochschild/CodexAIGC.independent_audit.py",
                    "../CodexAIGC.RethlasDGFreeClassification/agents/generation/results/CodexAIGC.dg_free_112_minimal_hochschild/CodexAIGC.blueprint_verified.clean.md",
                    "completed",
                    "Independent auditor reproduced 28/8/1000/78 and Burnside 7488. The first verifier accepted an encoding-corrupt payload, which was archived; deterministic raw-rollout recovery followed by clean run 20260825T162539Z_903cce37a123 returned correct with zero findings. Verification SHA256 9799efd5065850dd253af99187b7b9428b9a1ab8bb793808daaa93874de9709a.",
                    "d4a485bb25400a719962c5e5b6d46c05fb5ad019d93c9ffd35696d628db59504",
                ),
                (
                    "EXP-F3-112-CLASSIFICATION",
                    "Compute the complete F3 DG-isomorphism census for profile (1,1,2) by structured minimal cohomology and direct full-group action, then add the two rank-one orbits.",
                    "F3; actual nonunital bar HH^3_nu; full graded automorphism group GL2(F3) semidirect scaling and quadratic translations, order 7776.",
                    "CodexAIGC.f3_minimal_classification/CodexAIGC.classify_minimal_f3_112.py",
                    "CodexAIGC.f3_minimal_classification/CodexAIGC.f3_minimal_classification.json",
                    "completed",
                    "CHECK PASS: 121 based products / 8 blocks; 17865 minimal points / 188 orbits; direct action and cohomology representatives match; nonminimal orbit sizes 648 and 1296; full total 19809 / 190.",
                    "c83b47a5dfa82f471de062368213981abe17f3f2d30e6cfcf3a03a9110fe9940",
                ),
                (
                    "EXP-F2-122-COPRODUCT",
                    "Compute the complete F2 DG-isomorphism census for profile (1,2,2), its coproduct factorizations, and a bounded cancellation-counterexample search.",
                    "F2; generator degrees (1,2,2); full GL2(F2) semidirect quadratic-translation group of order 24; strict DG isomorphism.",
                    "CodexAIGC.f2_122_coproduct/CodexAIGC.enumerate_f2_122.py",
                    "CodexAIGC.f2_122_coproduct/CodexAIGC.f2_122_orbits.json",
                    "completed",
                    "Both main and independent frozenset-word implementations pass check-only: 8192 candidates, 128 square-zero points, 18 orbits, Burnside 432, 7/11 decomposable split, and no counterexample in the bounded profile.",
                    "355879d0e9abe6d809505620114132bbdbf28c6de015db52963fc949585f5fde",
                ),
                (
                    "EXP-WEIGHTED-GENERAL-FRAMEWORK",
                    "Prove and arithmetically regress the strict orbit framework for every finite positive weighted generator profile.",
                    "Arbitrary field for the theorem; explicit free-word finite-field regressions; strict degree-preserving DG isomorphisms.",
                    "CodexAIGC.weighted_general_framework/CodexAIGC.verify_weighted_profile_formulas.py",
                    "CodexAIGC.weighted_general_framework/CodexAIGC.weighted_profile_formula_checks.json",
                    "completed",
                    "The universal-property proof gives the full triangular group and quadratic locus; explicit words reproduce completed M, E, minimal-dimension, and group-order values.",
                    "a3021fc62fa5fd1edea60c07bb9fc4ddb8d3d1c81965b67d1bf0c7244eb829e9",
                ),
                (
                    "EXP-LEAN-RANK-ONE-NORMALIZATION",
                    "Formally verify the finite-coordinate adapted basis, z-translation, square-zero consequence, and residual stabilizer facts used in rank-one normalization.",
                    "F2^2 finite coordinate model; ambient tensor products and full induced quadratic basis change are outside this certificate.",
                    "CodexAIGC.lean/CodexAIGC.RankOneNormalization.lean",
                    "CodexAIGC.lean/CodexAIGC.README.md",
                    "completed",
                    "Lean 4.31.0 compiled with no Mathlib, sorry, admit, or axiom; the degree-two translation is proved involutive and the kernel vector is unique and stabilizer-fixed.",
                    "5fd86943f63dc861fb2468253e12277372960822a02d28154db0aaf0e493cd1c",
                ),
                (
                    "EXP-PROP62-BOUNDARY",
                    "Compute the full RHom_A(k,A) cohomology under Proposition 6.2 and audit the n=0,1 boundary.",
                    "Original Definition 6.1; free associative cohomology on n degree-one classes; all-degree word-basis calculation.",
                    "CodexAIGC.prop62_audit/CodexAIGC.verify_prop62_boundary.py",
                    "CodexAIGC.prop62_audit/CodexAIGC.verification.json",
                    "completed",
                    "Exact matrices for n=0..4 and degrees 0..5 match dim H0=n and dim Hm=n^(m-1)(n^2-1) for n>=1, with the n=0 copy of k checked separately; proof shows ranks are field-independent.",
                    "46b145b3249708270766bdd3967f50470569592c8c6e3cff0b88d8b54269a628",
                ),
                (
                    "EXP-RANK-ONE-CALABI-YAU",
                    "Audit Remark 6.3 by computing RHom over the graded enveloping algebra for T_k(x), |x|=1, d=0.",
                    "Standard graded opposite; right A^e-module convention; the valid differential relation is L-R, including the characteristic-two specialization.",
                    "CodexAIGC.prop62_audit/CodexAIGC.verify_rank_one_cy.py",
                    "CodexAIGC.prop62_audit/CodexAIGC.rank_one_cy_verification.json",
                    "completed",
                    "Q and F2 PBW matrix ranks, quotient dimensions, right A^e-linearity, signs, and shifts pass through degree 12; explicit proof gives RHom_{A^e}(A,A^e) isomorphic to A.",
                    "15f46728f2d46e7342eca7f5a22952982c2464e99331e85ea203a9717a5d538e",
                ),
                (
                    "EXP-F5-112-CLASSIFICATION",
                    "Compute the complete F5 strict DG-isomorphism census for profile (1,1,2).",
                    "F5; actual nonunital bar HH3; full graded automorphism group of order 1200000; structured legal-locus enumeration.",
                    "CodexAIGC.f5_minimal_classification/CodexAIGC.classify_f5_112.py",
                    "CodexAIGC.f5_minimal_classification/CodexAIGC.f5_minimal_classification.json",
                    "completed",
                    "793 based associative products / 8 blocks; 732025 minimal points / 903 orbits; direct full-generator closure matches HH representatives; two nonminimal orbits; total 807025 / 905.",
                    "e1f3e5dc34ba519f004267afbc73b2a258fdd79309722f0de454f31d5b4e3dab",
                ),
                (
                    "EXP-F2-NEXT-COPRODUCT-WINDOWS",
                    "Compute seven further F2 profile orbit/factorization tables and a fixed-common-factor bounded cancellation search.",
                    "Strict DG isomorphism; only the seven frozen target profiles; no inference to arbitrary weighted profiles.",
                    "CodexAIGC.f2_next_coproduct_search/CodexAIGC.enumerate_f2_next_profiles.py",
                    "CodexAIGC.f2_next_coproduct_search/CodexAIGC.f2_next_profiles_orbits.json",
                    "completed",
                    "Main and independent literal-word implementations agree on every orbit, Burnside count, decomposition, atomic multiset, and all 57 stabilization maps; zero bounded cancellation counterexamples.",
                    "532585c0da874c7cca4e0be471df16a1e10708257e684183743bbf9ebd3add7e",
                ),
                (
                    "EXP-F7-112-CLASSIFICATION",
                    "Compute the complete F7 strict DG-isomorphism census for profile (1,1,2).",
                    "F7; actual nonunital bar HH3; full triangular graded automorphism group; blockwise exact structural quotient.",
                    "CodexAIGC.f7_minimal_classification/CodexAIGC.classify_f7_112.py",
                    "CodexAIGC.f7_minimal_classification/CodexAIGC.f7_minimal_classification.json",
                    "completed",
                    "All 7^8 products, eight blocks, two independent HH3/Burnside auditors; 9050545/3001 minimal and 806736/2 nonminimal; total 9857281/3003.",
                    "d551b96db6cdaf9aadfa4a6fdd6856c28666402506ea53874805a2d2266922dc",
                ),
                (
                    "EXP-F2-113-CLASSIFICATION",
                    "Compute the complete F2 profile (1,1,3) orbit, HH4, coproduct, and bounded cancellation tables.",
                    "F2; all differentials minimal; actual nonunital HH4; full 1536-element triangular group; strict DG isomorphism.",
                    "CodexAIGC.f2_113_classification/CodexAIGC.classify_f2_113.py",
                    "CodexAIGC.f2_113_classification/CodexAIGC.f2_113_classification.json",
                    "completed",
                    "Primary and independent literal-word implementations agree on 70432 raw points, 11098 orbits, Burnside 17046528, 16/11082 coproduct split, and all 17 stabilization maps.",
                    "43822d8b00d4c8f05f0bd5b2c23489f7e9967c10995db2d6b534fe83164804b8",
                ),
                (
                    "EXP-LEAN-FULL-53-SLOTS",
                    "Formally derive all 53 F2 free-word coefficient slots and prove their equivalence to generator-square-zero.",
                    "Finite sparse noncommutative word model through weights 3 and 4; no abstract unbounded tensor-algebra packaging.",
                    "CodexAIGC.lean/CodexAIGC.Full53CoefficientSlots.lean",
                    "CodexAIGC.lean/CodexAIGC.README.md",
                    "completed",
                    "Lean 4.31.0 compiled without Mathlib, sorry, admit, or axioms; independent recursive differentiator, exhaustive support, 24+29 formulas, and square-zero iff theorem.",
                    "6897a7cb9a5f3f5b8a157f3f58244cb09509860b2bbf88c8eec9bad9454f7e17",
                ),
                (
                    "EXP-LEAN-GENERATOR-SQUARE-ZERO-EXTENSION",
                    "Propagate generator-square-zero to every word and finite sparse polynomial in the concrete F2 free algebra.",
                    "Lean 4.31.0; sparse noncommutative F2 words and finite polynomials; reuses the frozen 53-slot definitions.",
                    "CodexAIGC.lean/CodexAIGC.GeneratorSquareZeroExtension.lean",
                    "CodexAIGC.lean/CodexAIGC.README.md",
                    "completed",
                    "The append identity, word induction, polynomial induction, and both 53-slot/formula corollaries compile without Mathlib, sorry, admit, or axioms.",
                    "1824c912db6689972b44d282c087c225e6f9ff528cd33d8f060465e167ff63b5",
                ),
                (
                    "EXP-ALL-FINITE-FIELD-112-COUNT",
                    "Derive the all-finite-field strict class-count formula for profile (1,1,2).",
                    "All finite fields; zero-block diagonal GL2 x scalar tensor action, seven nonzero algebra blocks, and two arbitrary-field rank-one classes.",
                    "CodexAIGC.zero_block_burnside/CodexAIGC.zero_block_burnside.py",
                    "CodexAIGC.zero_block_burnside/CodexAIGC.zero_block_burnside.json",
                    "completed",
                    "Four-conjugacy-type Burnside sum, direct prime-field tensor matrices, 17 integral Smith records, separability, and genuine GF(4), GF(8), GF(9) block checks all pass.",
                    "422fb31a21855ef1ae58d7b0b582d243d57b8f0b1ed8dc62b965331a457b9fff",
                ),
                (
                    "EXP-ALL-FINITE-FIELD-113-COUNT",
                    "Derive the all-finite-field strict class-count formula for profile (1,1,3).",
                    "All finite fields; zero-block diagonal GL2 x scalar four-tensor action and seven nonzero two-dimensional algebra blocks controlled by actual nonunital HH4.",
                    "CodexAIGC.all_finite_field_113/CodexAIGC.finite_field_113.py",
                    "CodexAIGC.all_finite_field_113/CodexAIGC.all_finite_field_113.json",
                    "completed",
                    "Four-conjugacy-type PORC proof, full elementwise 16x16 checks for q=2,3,4,5,7,8,9, genuine extension-field arithmetic, and an independent characters/Aut/bar-rank/Smith verifier all pass.",
                    "b8923f57d980eaa630699b2e000291a3d9f98324a8e57fee21426641aff45a88",
                ),
                (
                    "EXP-INFINITE-ZERO-BLOCK-GEOMETRY",
                    "Construct explicit separating invariants and geometric quotients for the zero-product (1,1,2) tensor block over arbitrary fields.",
                    "Arbitrary field on the rank-two dense open stratum; characteristic not 3 on the generic rank-one E*K!=0 charts; strict diagonal GL2 x scalar DG-isomorphism action.",
                    "CodexAIGC.infinite_zero_block/CodexAIGC.verify_infinite_zero_block.py",
                    "CodexAIGC.infinite_zero_block/CodexAIGC.infinite_zero_block_certificate.json",
                    "completed",
                    "Check-only PASS: universal W and N identities, regular product decomposition and A4 quotient, complete F2/F3 rank-two orbit fibers, characteristic-not-three symmetric splitting, and generic rank-one chart transitions; two independent audits green.",
                    "31a422f8dfed3c50b0be6d10543ad448cdebffdc450cf58610f84e2688803801",
                ),
                (
                    "EXP-DG-POLYNOMIAL-VERONESE-AUDIT",
                    "Independently recompute the cohomology of the nontrivial DG polynomial normal form and audit the downstream smoothness, Gorenstein, and Calabi-Yau claims in arXiv:1711.01156v1.",
                    "Ordinary commutative polynomial underlying algebra with degree-one generators and cochain differential d(x_i)=x_1*x_i; arbitrary characteristic for the proof; finite matrix regressions over F2, F3, and F5.",
                    "CodexAIGC.dg_polynomial_veronese_audit/CodexAIGC.verify_veronese_cohomology.py",
                    "CodexAIGC.dg_polynomial_veronese_audit/CodexAIGC.veronese_cohomology_certificate.json",
                    "completed",
                    "Check-only PASS: 198 monomial-matrix cohomology dimensions through degree 10, polynomial-versus-Veronese dimension gaps, singular embedding dimensions, and Gorenstein h-vector parity; accompanied by a full 20-page source audit.",
                    "be7d3c6d79a526172303a6b8df6885d3e68ecc0886c41f12bc19013de7d1e7e6",
                ),
                (
                    "EXP-PROFILE-11R-SIGNS",
                    "Prove the signed minimal classification and exact graded A-infinity interpretation for every profile (1,1,r), r at least 2.",
                    "Arbitrary field; integral free-word identities; minimal uncurved nonunital A-infinity objects of graded dimension 2t^0+t^(1-r); strict degree-preserving DG isomorphisms.",
                    "CodexAIGC.profile_11r_framework/CodexAIGC.verify_profile_11r_signs.py",
                    "CodexAIGC.profile_11r_framework/CodexAIGC.profile_11r_sign_checks.json",
                    "completed",
                    "PASS for r=2..8: signed DG expansion, Hochschild differential, passive and active coordinate laws, degree-forced m_2/m_(r+1) support, and the full degree-preserving F_1/F_r isomorphism formula.",
                    "6d010bfe40b0f916271b734ab5267e1180befac8d0ec294a00121a1c4a78243c",
                ),
                (
                    "EXP-RANK1-ZERO-BOUNDARY-CHAR-NE-3",
                    "Classify the complete rank-one zero-product boundary in characteristic not three, including degenerate strata and chart gluing.",
                    "Arbitrary fields of characteristic not three; fixed-row parabolic action; strict k-rational orbits with scheme-fiber distinctions retained.",
                    "CodexAIGC.infinite_zero_rank1_boundary/CodexAIGC.verify_rank1_boundary.py",
                    "CodexAIGC.infinite_zero_rank1_boundary/CodexAIGC.rank1_boundary_certificate.json",
                    "completed",
                    "Check-only PASS: action formulas, normal forms, stabilizers, chart weights, characteristic-two saturation, and exact finite-field orbit fibers; independent audit green.",
                    "9eb4860e7ebdf300713e8561f8ccfa1005f1bdecab9067da4098fd004c698db0",
                ),
                (
                    "EXP-RANK1-ZERO-BOUNDARY-CHAR3",
                    "Classify the complete rank-one zero-product boundary over characteristic-three fields.",
                    "Arbitrary characteristic-three fields for the theorem; complete F3 tensor/action regression and an independent GF9 count.",
                    "CodexAIGC.char3_rank1_boundary/CodexAIGC.verify_char3_rank1.py",
                    "CodexAIGC.char3_rank1_boundary/CodexAIGC.char3_rank1_certificate.json",
                    "completed",
                    "Check-only PASS: affine action, mutually exclusive normal forms, chart transitions, complete F3 orbit split, and q(q+2)^2 finite-field formula; independent GF9 audit green.",
                    "3f8fba2a3b6a88a02bb75172dfbf5d8e75cf1618fa433c9584c805b7c2770188",
                ),
                (
                    "EXP-BINARY-CUBIC-BOUNDARY",
                    "Classify the rank-zero zero-product boundary through cubic-algebra and divided-cubic data with exact characteristic boundaries.",
                    "Diagonal GL2 x Gm action on Gamma^3; ordinary binary cubics only in characteristic not three; perfect-field normal forms in characteristic three.",
                    "CodexAIGC.binary_cubic_boundary/CodexAIGC.verify_binary_cubic_boundary.py",
                    "CodexAIGC.binary_cubic_boundary/CodexAIGC.binary_cubic_boundary_certificate.json",
                    "completed",
                    "Check-only PASS after the characteristic-three scope repair: split action identities, cubic-algebra correspondence, singular and etale strata, perfect-characteristic-three F3/F9 orbit checks, manifest verification, and independent P0-P3 audit green.",
                    "b095221128826b248a4b8b50de5705ded5fd4277339d4cc2074d926153a6f4e7",
                ),
                (
                    "EXP-NONZERO-BLOCKS-ARBITRARY-FIELD",
                    "Classify all nonzero minimal (1,1,2) blocks as strict k-rational orbit sets and determine their coproduct support.",
                    "Arbitrary fields; actual nonunital HH3; k-valued characters and Aut(B)(k) stabilizers; full nonreduced schemes and quotient stacks excluded.",
                    "CodexAIGC.infinite_nonzero_blocks/CodexAIGC.verify_infinite_nonzero_blocks.py",
                    "CodexAIGC.infinite_nonzero_blocks/CodexAIGC.infinite_nonzero_blocks_certificate.json",
                    "completed",
                    "Check PASS: integral Smith ranks, Aut pullback weights, all finite-prime block tables, purely inseparable contraction, rational stabilizers, and the 13+#QExt versus 12 coproduct split; scheme-level overclaim removed and re-audited.",
                    "3b6eaa65615c252c3c9de87adc7acc497c354e03e16f90ebc0a947cb5b8cb620",
                ),
                (
                    "EXP-ZERO-BLOCK-COPRODUCT-BOUNDARY",
                    "Prove the arbitrary-field coproduct criterion for the zero-product minimal block and combine it with the separately proved nonzero and nonminimal strata to recover the complete profile decomposition counts.",
                    "Arbitrary fields; strict connected DG free algebras; all proper generator-profile splits; no cancellation or unique-factorization claim.",
                    "CodexAIGC.zero_block_coproduct_boundary/CodexAIGC.verify_zero_block_coproduct.py",
                    "CodexAIGC.zero_block_coproduct_boundary/CodexAIGC.zero_block_coproduct_certificate.json",
                    "completed",
                    "Check-only PASS for the zero or pure-cube criterion, q=2,3,5,7 tensor counts and invariance, contraction rank checks, and frozen F2 dependency; the full 17+#QExt formula additionally uses EXP-NONZERO-BLOCKS-ARBITRARY-FIELD and the general-field nonminimal theorem.",
                    "92eb2eacf79ddecead341d62f6f384e66e5535f242cde81301c2c1788dfad437",
                ),
                (
                    "EXP-RANK0-ARBITRARY-CHAR2",
                    "Complete the strict rank-zero orbit table over arbitrary characteristic-two fields and verify the six cubic-algebra families.",
                    "Arbitrary imperfect characteristic-two fields; strict k-point twisted binary-cubic orbits; stack inertia retained as separate data.",
                    "CodexAIGC.arbitrary_char2_rankzero/CodexAIGC.verify_arbitrary_char2_rankzero.py",
                    "CodexAIGC.arbitrary_char2_rankzero/CodexAIGC.arbitrary_char2_rankzero_certificate.json",
                    "completed",
                    "Check-only PASS for generic multiplication certificates and the complete F2 based-table census; independent P0-P3 audit green. Main result: 4+#QExt_2(k)+#FExt_3(k).",
                    "3575c4be70638cd82df29d054a71c137971ccaede9e188f7ff107b1ea00eb190",
                ),
                (
                    "EXP-RANK0-IMPERFECT-CHAR3",
                    "Complete the strict rank-zero orbit table over every characteristic-three field.",
                    "K=k^3; twisted GL2(k) action; actual embedded degree-three intermediate fields index nonrational projective-Q strata; strict k-points only.",
                    "CodexAIGC.imperfect_char3_rankzero/CodexAIGC.verify_imperfect_char3_rankzero.py",
                    "CodexAIGC.imperfect_char3_rankzero/CodexAIGC.imperfect_char3_rankzero_certificate.json",
                    "completed",
                    "Check-only PASS after P3 repair: symbolic Mobius transporters, rational fibers, Lie stabilizers, exhaustive F3 scan, and function-field examples. Independent P0-P3 audit green.",
                    "7a34d4360dd81b18bcf8411bcfd03e6807d3840574eb5737cee9f5823795f35f",
                ),
                (
                    "EXP-WEIGHTED-LINEARIZABLE-CANCELLATION",
                    "Prove cancellation for the linearizable isoclass submonoid and ambient Krull--Schmidt for separated supports.",
                    "Arbitrary fields for the theorem; strict tensor-DG isomorphism; finite F2 weights 4,5,6 regression is sanity-only.",
                    "CodexAIGC.weighted_linearizable_cancellation/CodexAIGC.verify_linearizable_primary.py",
                    "CodexAIGC.weighted_linearizable_cancellation/CodexAIGC.linearizable_primary_certificate.json",
                    "completed",
                    "Both independent verifiers PASS: 499 raw candidates, 207 square-zero complexes, 61 orbits, 318 stabilization maps, 443 source evaluations, and zero cancellation collisions; independent P0-P3 audit green.",
                    "dc871121d34ab9331037b5faae042fac023c4860fb2dc05370334727ad02cfa0",
                ),
            ],
        )
        session7_experiments = [
            (
                "EXP-LEAN-ABSTRACT-F2-DERIVATION",
                "Formalize the arbitrary-letter F2 sparse free-word derivation and prove exact specialization to the frozen three-letter 53-slot implementation.",
                "Lean 4.31.0; Bool/XOR coefficients; arbitrary letter type and finite sparse generator values; no arbitrary-ring Koszul theorem or tensor-quotient universal property.",
                "CodexAIGC.lean/CodexAIGC.AbstractF2FreeDerivation.lean",
                "CodexAIGC.lean/CodexAIGC.manifest.json",
                "completed",
                "Both new sources compile; existence, uniqueness, word/polynomial Leibniz, second-Leibniz cancellation, generator-to-all-polynomial square-zero, and exact concrete specialization pass; independent P0-P3 audit green.",
                "01608237ea08c5cab8a362cf4c58d890ad16bb58f60994f4c14dbb800a5fee8d",
            ),
            (
                "EXP-WEIGHTED-FRONTIER2-PRIMARY",
                "Stress-test the generator-separated and full three-layer Krull--Schmidt frontiers with the complete nonlinear triangular action.",
                "F2; weights {3,5,6}; dimensions 0..2 per weight and nonzero total dimension <=5; computation is regression only, not proof of the arbitrary-field theorem.",
                "CodexAIGC.weighted_cancellation_frontier2/CodexAIGC.enumerate_frontier2.py",
                "CodexAIGC.weighted_cancellation_frontier2/CodexAIGC.frontier2_results.json",
                "completed",
                "PASS: 25 profiles, 1526 differentials, 96 strict orbits, 78 decomposable orbits, 241 stabilization maps, 368 source evaluations, zero atom ambiguity, and zero cancellation collisions.",
                "656175b0c599650d752d165bef110218072fca118806765a891fb2ecbdb647e2",
            ),
            (
                "EXP-WEIGHTED-FRONTIER2-INDEPENDENT",
                "Independently verify the full three-layer F2 orbit, factorization, and stabilization data using literal noncommutative words.",
                "No import of the primary enumerator; complete swap/shear and Y-to-Y+XX triangular generators; the paper theorem remains logically independent of the finite window.",
                "CodexAIGC.weighted_cancellation_frontier2/CodexAIGC.verify_frontier2_literal.py",
                "CodexAIGC.weighted_cancellation_frontier2/CodexAIGC.frontier2_literal_certificate.json",
                "completed",
                "Independent literal-word PASS and exact agreement with the primary payload; independent P0-P3 mathematical audit green.",
                "baeade54fa2b4ab13792aadc1f9ecaecd11d94e6cccc29f0df5ceb79d8a0c379",
            ),
            (
                "EXP-SMALLCHAR-RANKZERO-INERTIA",
                "Verify the rank-zero ineffective-kernel split and all pointwise characteristic-two and characteristic-three stabilizer group schemes.",
                "Scheme-level stabilizers over test rings; strict normal forms from R040/R041; rational point counts are never substituted for group schemes.",
                "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.verify_smallchar_rankzero_inertia.py",
                "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.smallchar_rankzero_inertia_certificate.json",
                "completed",
                "Both primary and independent verifiers PASS after repair of the separable quadratic row; genuine F4 regression confirms 2 to 6 rational-point splitting; final independent audit green.",
                "144cb4da9239137d2616fdfaba703f318f7ee50e5f126269d53429f3a9b7ea04",
            ),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO experiments
                (experiment_id, objective, convention, implementation_path,
                 result_path, status, verification, artifact_hash)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            session7_experiments,
        )
        connection.executemany(
            """
            UPDATE experiments
            SET objective=?,
                convention=?,
                implementation_path=?,
                result_path=?,
                status=?,
                verification=?,
                artifact_hash=?,
                updated_at=CURRENT_TIMESTAMP
            WHERE experiment_id=?
            """,
            [
                (
                    objective,
                    convention,
                    implementation_path,
                    result_path,
                    status,
                    verification,
                    artifact_hash,
                    experiment_id,
                )
                for (
                    experiment_id,
                    objective,
                    convention,
                    implementation_path,
                    result_path,
                    status,
                    verification,
                    artifact_hash,
                ) in session7_experiments
            ],
        )
        paper_rows = []
        paper_catalogs = (
            (PAPERS_JSON, "CodexAIGC.literature_work"),
            (
                BINARY_CUBIC_PAPERS_JSON,
                "CodexAIGC.binary_cubic_boundary/CodexAIGC.literature",
            ),
        )
        for catalog_path, local_prefix in paper_catalogs:
            if not catalog_path.exists():
                continue
            paper_document = json.loads(catalog_path.read_text(encoding="utf-8"))
            for paper in paper_document["papers_by_title"].values():
                local_path = paper.get("local_path", "")
                if local_path:
                    local_path = f"{local_prefix}/{local_path}"
                paper_rows.append(
                    (
                        paper["title"],
                        paper["status"],
                        json.dumps(paper.get("authors", []), ensure_ascii=False),
                        paper.get("arxiv_id"),
                        paper.get("year_or_version_date"),
                        paper.get("subject_area"),
                        paper.get("source_url"),
                        local_path,
                        json.dumps(paper.get("download_attempts", {}), ensure_ascii=False),
                        paper.get("found_from", ""),
                        json.dumps(paper.get("cited_by_read_papers", []), ensure_ascii=False),
                        paper.get("related", ""),
                    )
                )
        if paper_rows:
            connection.executemany(
                """
                INSERT OR REPLACE INTO papers
                    (title, status, authors, arxiv_id, year_or_version_date,
                     subject_area, source_url, local_path, download_attempts,
                     found_from, cited_by_read_papers, related, updated_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, CURRENT_TIMESTAMP)
                """,
                paper_rows,
            )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-LITERATURE-001",
                "2026-08-25T00:00:00+08:00",
                "2026-08-26T00:45:00+08:00",
                "Audited all 29 pages of arXiv:1805.02001v1 and read twelve related primary papers. The standard tensor-algebra construction dualizes to associative, generally noncommutative, nonunital algebras; the weighted (1,1,2) problem is naturally truncated A-infinity data. Recorded classification conflicts, source-level label/sign errors, a missing n>=2 hypothesis candidate, three distinct coproduct notions, the finite-dimensional ideal-decomposition theorem used for standard-layer cancellation, and the precise normalized Hochschild convention for the minimal cubic class.",
                json.dumps(
                    [
                        "CodexAIGC.literature_work/CodexAIGC.1805.02001v1.page_audit.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.related_reading_notes.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.papers.json",
                        "CodexAIGC.literature_work/CodexAIGC.session-001.summary.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.Bordemann1997.NonassociativeAlgebras.pdf",
                    ]
                ),
                json.dumps(
                    [
                        "Check Proposition 6.2 for n=0 and n=1.",
                        "Continue the open-ended page/session corpus beyond the current thirteen-paper snapshot.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-RESEARCH-001",
                "2026-08-25T00:00:00+08:00",
                "2026-08-26T00:45:00+08:00",
                "Established the corrected associative-nonunital standard dictionary; completed exact F2 and F3 profile (1,1,2) classifications; proved the minimal nonunital Hochschild and restricted A-infinity model; proved arbitrary-field rank-one normal forms; reduced the paper's Section 4 tables; verified two Lean certificates; analyzed coproducts and exact F2 profiles (1,1,2) and (1,2,2); and ran independent Rethlas proof and finite audits.",
                json.dumps(
                    [
                        "CodexAIGC.README.md",
                        "CodexAIGC.01_research_ledger.md",
                        "CodexAIGC.02_classification_theorems.md",
                        "CodexAIGC.03_session_001_summary.zh-CN.md",
                        "CodexAIGC.enumeration_independent/CodexAIGC.representatives.jsonl",
                        "CodexAIGC.minimal_classification/CodexAIGC.minimal_classification.json",
                        "CodexAIGC.f3_minimal_classification/CodexAIGC.f3_minimal_classification.json",
                        "CodexAIGC.f2_122_coproduct/CodexAIGC.f2_122_orbits.json",
                        "CodexAIGC.Rethlas_audit_summary.zh-CN.md",
                        "CodexAIGC.rethlas_encoding_audit/CodexAIGC.encoding_audit_manifest.json",
                    ]
                ),
                json.dumps(
                    [
                        "Compute the F5 minimal orbit table.",
                        "Decide weighted coproduct cancellation beyond the finite profile windows.",
                        "Formalize rank-one normalization and the full 53-slot argument in Lean.",
                        "Continue the page/session literature corpus and audit Proposition 6.2 at small n.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-LITERATURE-002",
                "2026-08-26T00:45:00+08:00",
                "2026-08-26T01:34:00+08:00",
                "Upgraded the Proposition 6.2 low-rank suspicion to a full all-degree counterexample and corrected n>=2 theorem; proved independently that the rank-one zero-differential tensor algebra is 0-Calabi-Yau, refuting Remark 6.3; downloaded arXiv:1711.01156v1 and performed a clearly bounded targeted source verification of Theorem 6.4 and Corollary 6.5.",
                json.dumps(
                    [
                        "CodexAIGC.prop62_audit/CodexAIGC.prop62_audit.zh-CN.md",
                        "CodexAIGC.prop62_audit/CodexAIGC.remark63_rank_one_cy.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.1711.01156v1.targeted_reading.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.1805.02001v1.page_audit.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.session-002.summary.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.search_log.md",
                        "CodexAIGC.literature_work/CodexAIGC.papers.json",
                    ]
                ),
                json.dumps(
                    [
                        "Perform a full page-by-page audit of arXiv:1711.01156v1 rather than only the current targeted verification.",
                        "Continue the source dependency audit of the target paper beyond Proposition 6.2 and Remark 6.3.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-RESEARCH-002",
                "2026-08-26T00:45:00+08:00",
                "2026-08-26T01:34:00+08:00",
                "Proved the general finite weighted-profile quadratic-locus/triangular-group orbit theorem; completed the exact F5 (1,1,2) census with 807025 points and 905 classes; added a third Lean rank-one normalization certificate; resolved Proposition 6.2 and Remark 6.3 at small rank; and completed seven further exact F2 coproduct/cancellation windows with two independent implementations.",
                json.dumps(
                    [
                        "CodexAIGC.04_session_002_summary.zh-CN.md",
                        "CodexAIGC.weighted_general_framework/CodexAIGC.weighted_orbit_framework.zh-CN.md",
                        "CodexAIGC.f5_minimal_classification/CodexAIGC.f5_minimal_classification.json",
                        "CodexAIGC.lean/CodexAIGC.RankOneNormalization.lean",
                        "CodexAIGC.prop62_audit/CodexAIGC.manifest.json",
                        "CodexAIGC.f2_next_coproduct_search/CodexAIGC.f2_next_profiles_orbits.json",
                    ]
                ),
                json.dumps(
                    [
                        "Compute F7 and begin infinite/nonclosed-field orbit geometry.",
                        "Find or rule out weighted cancellation counterexamples beyond the frozen finite windows.",
                        "Package the two rank-one Lean files as an ambient tensor-DG theorem and formalize all 53 slots.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-RESEARCH-003",
                "2026-08-26T01:34:00+08:00",
                "2026-08-26T02:36:02+08:00",
                "Proved the uniform signed minimal classification for every profile (1,1,r), including the exact full degree-preserving A-infinity interpretation; derived the strict (1,1,2) class-count formula over every finite field; completed the exact F7 (1,1,2) and F2 (1,1,3) censuses with coproduct data; and compiled the Lean certificate deriving all 53 F2 square-zero coefficient slots.",
                json.dumps(
                    [
                        "CodexAIGC.05_session_003_summary.zh-CN.md",
                        "CodexAIGC.02_classification_theorems.md",
                        "CodexAIGC.profile_11r_framework/CodexAIGC.profile_11r_theorem.zh-CN.md",
                        "CodexAIGC.profile_11r_framework/CodexAIGC.profile_11r_sign_checks.json",
                        "CodexAIGC.zero_block_burnside/CodexAIGC.zero_block_burnside_theorem.zh-CN.md",
                        "CodexAIGC.zero_block_burnside/CodexAIGC.zero_block_burnside.json",
                        "CodexAIGC.f7_minimal_classification/CodexAIGC.f7_minimal_classification.json",
                        "CodexAIGC.f2_113_classification/CodexAIGC.f2_113_classification.json",
                        "CodexAIGC.lean/CodexAIGC.Full53CoefficientSlots.lean",
                    ]
                ),
                json.dumps(
                    [
                        "Produce explicit separating invariants and orbit geometry over infinite and nonclosed fields.",
                        "Decide weighted coproduct cancellation or find a counterexample beyond the verified finite windows.",
                        "Lift the four Lean coordinate certificates to an abstract unbounded tensor-DG theorem and formalize the 80-orbit quotient.",
                        "Continue the full related-paper corpus and the page-by-page audit of arXiv:1711.01156v1.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-LITERATURE-003",
                "2026-08-26T02:36:02+08:00",
                "2026-08-26T03:49:30+08:00",
                "Completed a full 20/20-page audit of arXiv:1711.01156v1, including rendered visual verification of every formula-dense physical page. Corrected Proposition 5.1 from a free polynomial algebra to the second Veronese subalgebra, traced the consequences for formality, smoothness, Gorenstein, and Calabi-Yau claims, and recorded the precise rank-one conflict with arXiv:1805.02001v1. Added and downloaded the officially verified Ginzburg reference without claiming it was fully read.",
                json.dumps(
                    [
                        "CodexAIGC.literature_work/CodexAIGC.1711.01156v1.page_by_page.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.1711.01156v1.theorem_dependency.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.1711.01156v1.relation_to_1805.02001.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.session-003.1711.01156v1.summary.zh-CN.md",
                        "CodexAIGC.literature_work/CodexAIGC.1711.01156v1.audit_manifest.json",
                        "CodexAIGC.literature_work/CodexAIGC.papers.json",
                        "CodexAIGC.dg_polynomial_veronese_audit/CodexAIGC.veronese_correction.zh-CN.md",
                    ]
                ),
                json.dumps(
                    [
                        "Audit whether a journal version corrected the v1 second-Veronese error.",
                        "Continue the target paper's homological dependency audit beyond the completed rank-one and comparison-paper checks.",
                        "Develop the correction into a self-contained short note with fully sourced Veronese canonical-module details.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-RESEARCH-004",
                "2026-08-26T02:36:02+08:00",
                "2026-08-26T03:49:30+08:00",
                "Extended the Lean 53-slot theorem from generators to every concrete F2 word and finite sparse polynomial; derived the all-finite-field PORC class formula for profile (1,1,3); constructed an all-characteristic affine-four-space geometric quotient on the zero-product rank-two dense stratum and a characteristic-not-three generic rank-one atlas; and independently verified the second-Veronese correction to arXiv:1711.01156v1.",
                json.dumps(
                    [
                        "CodexAIGC.06_session_004_summary.zh-CN.md",
                        "CodexAIGC.02_classification_theorems.md",
                        "CodexAIGC.lean/CodexAIGC.GeneratorSquareZeroExtension.lean",
                        "CodexAIGC.all_finite_field_113/CodexAIGC.finite_field_113_theorem.zh-CN.md",
                        "CodexAIGC.infinite_zero_block/CodexAIGC.infinite_zero_block_theorem.zh-CN.md",
                        "CodexAIGC.infinite_zero_block/CodexAIGC.infinite_zero_block_certificate.json",
                        "CodexAIGC.dg_polynomial_veronese_audit/CodexAIGC.veronese_correction.zh-CN.md",
                        "CodexAIGC.dg_polynomial_veronese_audit/CodexAIGC.veronese_cohomology_certificate.json",
                    ]
                ),
                json.dumps(
                    [
                        "Complete the degenerate rank-one and rank-zero zero-block boundary over arbitrary fields.",
                        "Extend explicit infinite-field geometry to the seven nonzero algebra blocks.",
                        "Relate orbit strata to coproduct decomposability and weighted cancellation.",
                        "Formalize the arbitrary-base tensor algebra and full 80-orbit action in Lean.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-LITERATURE-004",
                "2026-08-26T03:49:30+08:00",
                "2026-08-26T04:59:09.786+08:00",
                "Built and audited the rank-zero binary-cubic primary-source packet. Six distinct papers and seven versioned PDFs/source archives were downloaded and read at the pages relevant to twisted GL2 orbits, Delone--Faddeev cubic algebras, orbit closures, covariants, automorphisms, and the untwisted-moduli exclusion. Cremona arXiv:2212.02120 is pinned to v4 with a separate v1/v4 correction audit.",
                json.dumps(
                    [
                        "CodexAIGC.binary_cubic_boundary/CodexAIGC.citations.md",
                        "CodexAIGC.binary_cubic_boundary/CodexAIGC.Cremona_2212.02120_version_audit.zh-CN.md",
                        "CodexAIGC.binary_cubic_boundary/CodexAIGC.literature/CodexAIGC.papers.json",
                        "CodexAIGC.binary_cubic_boundary/CodexAIGC.literature/CodexAIGC.search_log.md",
                        "CodexAIGC.binary_cubic_boundary/CodexAIGC.literature/CodexAIGC.session-001.summary.zh-CN.md",
                    ]
                ),
                json.dumps(
                    [
                        "Produce explicit singular cubic-algebra parameter tables over imperfect characteristic-two fields.",
                        "Continue primary-source investigation of divided powers and Frobenius-twisted binary forms in imperfect characteristic three.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-RESEARCH-005",
                "2026-08-26T03:49:30+08:00",
                "2026-08-26T04:59:09.786+08:00",
                "Completed the characteristic-not-three and characteristic-three rank-one zero-block boundaries; classified the rank-zero block by cubic-algebra data in characteristic not three and by divided-cubic normal forms over perfect characteristic-three fields; classified every nonzero minimal block as a strict k-rational orbit set; and proved the arbitrary-field coproduct decomposition formula for the full profile (1,1,2).",
                json.dumps(
                    [
                        "CodexAIGC.07_session_005_summary.zh-CN.md",
                        "CodexAIGC.02_classification_theorems.md",
                        "CodexAIGC.infinite_zero_rank1_boundary/CodexAIGC.rank1_boundary_theorem.zh-CN.md",
                        "CodexAIGC.infinite_zero_rank1_boundary/CodexAIGC.rank1_boundary_certificate.json",
                        "CodexAIGC.char3_rank1_boundary/CodexAIGC.char3_rank1_theorem.zh-CN.md",
                        "CodexAIGC.char3_rank1_boundary/CodexAIGC.char3_rank1_certificate.json",
                        "CodexAIGC.binary_cubic_boundary/CodexAIGC.binary_cubic_boundary_theorem.zh-CN.md",
                        "CodexAIGC.binary_cubic_boundary/CodexAIGC.binary_cubic_boundary_certificate.json",
                        "CodexAIGC.infinite_nonzero_blocks/CodexAIGC.infinite_nonzero_blocks_theorem.zh-CN.md",
                        "CodexAIGC.infinite_nonzero_blocks/CodexAIGC.infinite_nonzero_blocks_certificate.json",
                        "CodexAIGC.zero_block_coproduct_boundary/CodexAIGC.zero_block_coproduct_theorem.zh-CN.md",
                        "CodexAIGC.zero_block_coproduct_boundary/CodexAIGC.zero_block_coproduct_certificate.json",
                        "CodexAIGC.general_field_112/CodexAIGC.general_field_112_theorems.zh-CN.md",
                    ]
                ),
                json.dumps(
                    [
                        "Produce explicit rank-zero normal forms over imperfect fields of characteristics two and three.",
                        "Decide weighted coproduct cancellation or Krull--Schmidt beyond the completed profile-level decomposition theorem.",
                        "Package the arbitrary-base tensor algebra, triangular automorphism action, and finite 80-orbit quotient in Lean.",
                    ]
                ),
            ),
        )
        connection.execute(
            """
            INSERT OR REPLACE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "SESSION-RESEARCH-006",
                "2026-08-26T04:59:09.786+08:00",
                "2026-08-26T06:03:09.092+08:00",
                "Completed the strict rank-zero orbit classification over arbitrary imperfect fields of characteristics two and three; proved free-commutative factorization and cancellation for the linearizable isoclass submonoid and ambient Krull--Schmidt for separated supports; and assembled the complete strict k-rational (1,1,2) parameter classification over every field. No new papers were added; the characteristic-not-three argument reuses the existing version-pinned binary-cubic primary-source packet.",
                json.dumps(
                    [
                        "CodexAIGC.08_session_006_summary.zh-CN.md",
                        "CodexAIGC.01_research_ledger.md",
                        "CodexAIGC.02_classification_theorems.md",
                        "CodexAIGC.README.md",
                        "CodexAIGC.arbitrary_char2_rankzero/CodexAIGC.manifest.json",
                        "CodexAIGC.arbitrary_char2_rankzero/CodexAIGC.arbitrary_char2_rankzero_certificate.json",
                        "CodexAIGC.imperfect_char3_rankzero/CodexAIGC.manifest.json",
                        "CodexAIGC.imperfect_char3_rankzero/CodexAIGC.imperfect_char3_rankzero_certificate.json",
                        "CodexAIGC.weighted_linearizable_cancellation/CodexAIGC.manifest.json",
                        "CodexAIGC.weighted_linearizable_cancellation/CodexAIGC.linearizable_primary_certificate.json",
                        "CodexAIGC.weighted_linearizable_cancellation/CodexAIGC.linearizable_independent_certificate.json",
                    ]
                ),
                json.dumps(
                    [
                        "Classify the stabilizer group schemes and quotient-stack structure on the completed imperfect-characteristic rank-zero strict-orbit tables.",
                        "Decide weighted cancellation beyond the standard, linearizable, separated-support, and completed finite families.",
                        "Package the arbitrary-base tensor algebra, triangular automorphism action, and finite 80-orbit quotient in Lean.",
                    ]
                ),
            ),
        )
        session7_record = (
            "SESSION-RESEARCH-007",
            "2026-08-26T06:03:09.092+08:00",
            "2026-08-26T07:33:51.303+08:00",
            "Formalized the arbitrary-letter F2 free-word derivation and exact three-letter specialization in Lean; proved ambient factor heredity and Krull--Schmidt for every generator-separated support and the full {m,2m-1,2m} family with explicitly bounded cancellation quantifiers; classified pointwise characteristic-two and characteristic-three rank-zero stabilizer group schemes; and added a fully read Drensky--Yu free-associative cancellation source with its non-DG boundary. Independent audit repaired a real separable-quadratic inertia error and two weighted presentation-scope defects. Final root-integration audit added an explicit R017 refresh so existing and fresh databases agree in every non-time field, corrected the dual-number inertia to Krull dimension one with reduced G_m and Lie dimension two, synchronized Sections 11--12 to R044/R047/Q005, restricted the opening F2 baseline to Sections 1--12, corrected the README rank-zero completion tense, and recorded that the initially targeted arXiv:1711.01156 source check was later completed as a 20/20-page audit.",
            json.dumps(
                [
                    "CodexAIGC.09_session_007_summary.zh-CN.md",
                    "CodexAIGC.01_research_ledger.md",
                    "CodexAIGC.02_classification_theorems.md",
                    "CodexAIGC.README.md",
                    "CodexAIGC.lean/CodexAIGC.AbstractF2FreeDerivation.lean",
                    "CodexAIGC.lean/CodexAIGC.AbstractF2FreeDerivationSpecialization.lean",
                    "CodexAIGC.lean/CodexAIGC.manifest.json",
                    "CodexAIGC.weighted_cancellation_frontier2/CodexAIGC.manifest.json",
                    "CodexAIGC.weighted_cancellation_frontier2/CodexAIGC.frontier2_results.json",
                    "CodexAIGC.weighted_cancellation_frontier2/CodexAIGC.frontier2_literal_certificate.json",
                    "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.manifest.json",
                    "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.smallchar_rankzero_inertia_certificate.json",
                    "CodexAIGC.literature_work/CodexAIGC.math.0606517v1.page_by_page.zh-CN.md",
                    "CodexAIGC.literature_work/CodexAIGC.papers/CodexAIGC.math.0606517v1.pdf",
                ]
            ),
            json.dumps(
                [
                    "Construct the global rank-zero quotient stack and its coarse or good moduli, including nonrational characteristic-three descent forms.",
                    "Decide weighted cancellation beyond the standard, linearizable, generator-separated, and complete three-layer families.",
                    "Extend the arbitrary-letter F2 Lean theorem to arbitrary base rings with Koszul signs, a quotient tensor universal property, and the finite 80-orbit quotient.",
                ]
            ),
        )
        connection.execute(
            """
            INSERT OR IGNORE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            session7_record,
        )
        connection.execute(
            """
            UPDATE sessions
            SET started_at=?,
                ended_at=?,
                summary=?,
                artifacts=?,
                unresolved=?
            WHERE session_id=?
            """,
            (
                session7_record[1],
                session7_record[2],
                session7_record[3],
                session7_record[4],
                session7_record[5],
                session7_record[0],
            ),
        )
        session8_results = [
            (
                "R048",
                "Complete arbitrary-n three-layer classification and cancellation for m at least three",
                "For every field, every m>=3, and every fixed n>=2, strict tensor DG algebras supported in {m,nm-1,nm} are completely classified by [(X,ker L,q restricted to ker L)], rank L, and dim coker L. Triangular elimination gives reduced, D_(nm-1), and S_(nm) factors; the fixed-(m,n) family has ambient factor heredity, Krull--Schmidt uniqueness, and cancellation.",
                "proved",
                5,
                4,
                "Strict degree-preserving DG isomorphism. Cancellation quantifies A,B,C inside one fixed-(m,n) factor-closed family. Ambient enlarges only the factor-search category; no arbitrary outside-family common factor is claimed cancellable.",
                "Arbitrary-field weight/action/elimination proof and colored multioperator Krull--Schmidt; exact F2 (m,n)=(3,3) primary/literal regressions give 22 profiles, 66374 differentials, 2074 orbits, 350 stabilization fibers, and zero ambiguities/collisions; independent P0-P3 audit green; frozen manifest SHA256 f5dfd07b74c6811896c854ad8061b48a7b0153983a4911e84751b4dd46540ba3.",
            ),
            (
                "R049",
                "Complete m=2 three-layer homology residual classification and cancellation",
                "For every field and every fixed n>=2, strict tensor DG algebras supported in {2,2n-1,2n} are completely classified by rank C, rank L, and the reduced three-colored datum [(H2,H3,H4;q,a,b)] satisfying (id tensor q)a+(q tensor id)b=0. The normal form splits D_2 and D_(2n-1) blocks; the fixed-n family has ambient factor heredity, Krull--Schmidt uniqueness, and cancellation.",
                "proved",
                5,
                4,
                "Strict degree-preserving DG isomorphism. The n=2 equations retain the arbitrary-characteristic minus sign and coupled triangular action. Cancellation quantifies A,B,C inside one fixed-n family; ambient refers only to factor search. Old normal-form failure is not a cancellation counterexample.",
                "Complete signed d^2 equations, triangular action, homology reduction, and colored multioperator centroid/Fitting proof; F2 scalar profile has 7 strict orbits for n>=3 and 8 for n=2 in independent primary/literal implementations; independent P0-P3 audit green; frozen manifest SHA256 ba6ba13794515c948b104af1d447a57207b633f8afc65e23efc0a42117f7d6a2.",
            ),
            (
                "Q002",
                "Weighted coproduct cancellation",
                "Determine whether arbitrary weighted tensor-DG isoclass monoids satisfy cancellation or Krull--Schmidt unique factorization outside the proved standard, linearizable, generator-separated, and all fixed three-layer families {m,nm-1,nm}, m>=2, n>=2.",
                "question",
                4,
                4,
                "R014 solves the standard degree-one layer; R042 the linearizable submonoid; R045 every generator-separated support; R048/R049 every fixed three-layer family. Each theorem is factor-closed and does not cancel an arbitrary outside-family common factor.",
                "General weighted supports with more layers or other nonlinear triangular mixing remain open; exact finite windows remain consistent and have no bounded collision.",
            ),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO results
                (result_id, title, statement, status, importance, relevance,
                 assumptions, evidence)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            session8_results,
        )
        connection.executemany(
            """
            UPDATE results
            SET title=?,
                statement=?,
                status=?,
                importance=?,
                relevance=?,
                assumptions=?,
                evidence=?,
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id=?
            """,
            [
                (
                    title,
                    statement,
                    status,
                    importance,
                    relevance,
                    assumptions,
                    evidence,
                    result_id,
                )
                for (
                    result_id,
                    title,
                    statement,
                    status,
                    importance,
                    relevance,
                    assumptions,
                    evidence,
                ) in session8_results
            ],
        )
        connection.executemany(
            """
            INSERT OR IGNORE INTO dependencies
                (source_result_id, target_result_id, relation)
            VALUES (?, ?, ?)
            """,
            [
                ("R008", "R048", "coproduct and indecomposable-quotient operation used by"),
                ("R021", "R048", "weighted strict-isomorphism framework specialized by"),
                ("R045", "R048", "generator-separated reduced factor controlled by"),
                ("R046", "R048", "quadratic three-layer theorem generalized in n by"),
                ("R048", "Q002", "all m>=3 fixed-n three-layer families solved within"),
                ("R008", "R049", "coproduct and indecomposable-quotient operation used by"),
                ("R021", "R049", "weighted strict-isomorphism framework specialized by"),
                ("R048", "R049", "m=2 boundary left open by R048 and closed with enlarged datum by"),
                ("R049", "Q002", "all m=2 fixed-n three-layer families solved within"),
            ],
        )
        session8_experiments = [
            (
                "EXP-WEIGHTED-THREE-LAYER-NM-PRIMARY",
                "Enumerate and structurally classify the F2 (m,n)=(3,3) three-layer window, then test coproduct factorization and cancellation.",
                "F2; weights {3,8,9}; coordinate dimensions 0..2; nonzero total dimension <=4; full ordered-cubic triangular action; finite regression only.",
                "CodexAIGC.weighted_three_layer_nm/CodexAIGC.enumerate_three_layer_n3_f2.py",
                "CodexAIGC.weighted_three_layer_nm/CodexAIGC.three_layer_n3_results.json",
                "completed",
                "PASS: 22 profiles, 66374 square-zero differentials, 2074 strict orbits, 1938 atomic and 136 decomposable, 179 block-decomposition evaluations, 350 stabilization fibers, zero atom ambiguity, and zero cancellation collision.",
                "26369fcce7fa259a680088fb7a9574290604fab1c413880fa183336de9f95549",
            ),
            (
                "EXP-WEIGHTED-THREE-LAYER-NM-LITERAL",
                "Independently verify the F2 arbitrary-n three-layer regression with literal ordered noncommutative words.",
                "No import of the primary enumerator; literal complete triangular orbit construction and independent reduced invariant encoding.",
                "CodexAIGC.weighted_three_layer_nm/CodexAIGC.verify_three_layer_n3_literal.py",
                "CodexAIGC.weighted_three_layer_nm/CodexAIGC.three_layer_n3_literal_certificate.json",
                "completed",
                "Independent literal-word PASS; raw-state orbit partition, reduced invariant partition, factorization, stabilization, and the frozen primary payload agree exactly.",
                "00b15ef110060fdf4a5cfd919b42759ecc7bca3bc73ebde7580b2231d520c130",
            ),
            (
                "EXP-M2-THREE-LAYER-PRIMARY",
                "Enumerate the F2 scalar m=2 boundary, verify all signed coordinate equations, triangular orbits, and coproduct atom labels.",
                "F2; dim X=dim Z=dim Y=1; n=2 and stable n=3..8; ordered noncommutative words; finite regression only.",
                "CodexAIGC.m2_three_layer_boundary/CodexAIGC.enumerate_m2_boundary.py",
                "CodexAIGC.m2_three_layer_boundary/CodexAIGC.m2_boundary_results.json",
                "completed",
                "PASS: n>=3 has 16 raw, 8 square-zero, 7 strict orbits, 4/3 atomic/decomposable; n=2 has 32 raw, 10 square-zero, 8 strict orbits, 4/4 atomic/decomposable.",
                "e9d2f0a03bf9230ea1e37887765323854d5ad59b39a3ee23d78b1a07a1ccea7f",
            ),
            (
                "EXP-M2-THREE-LAYER-LITERAL",
                "Independently verify the F2 scalar m=2 boundary by literal derivation and chain-map orbit edges.",
                "No import of the primary program and no coordinate-action reuse; tests n=2 and stable n=3..10 with ordered words.",
                "CodexAIGC.m2_three_layer_boundary/CodexAIGC.verify_m2_boundary_literal.py",
                "CodexAIGC.m2_three_layer_boundary/CodexAIGC.m2_boundary_literal_certificate.json",
                "completed",
                "Independent literal PASS; every d^2 witness, orbit edge, orbit partition, atom partition, and primary payload comparison agrees.",
                "36425172359f87c5c64c657a71a6d4f997ae9380336eca66b5fafe8a99916360",
            ),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO experiments
                (experiment_id, objective, convention, implementation_path,
                 result_path, status, verification, artifact_hash)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            session8_experiments,
        )
        connection.executemany(
            """
            UPDATE experiments
            SET objective=?,
                convention=?,
                implementation_path=?,
                result_path=?,
                status=?,
                verification=?,
                artifact_hash=?,
                updated_at=CURRENT_TIMESTAMP
            WHERE experiment_id=?
            """,
            [
                (
                    objective,
                    convention,
                    implementation_path,
                    result_path,
                    status,
                    verification,
                    artifact_hash,
                    experiment_id,
                )
                for (
                    experiment_id,
                    objective,
                    convention,
                    implementation_path,
                    result_path,
                    status,
                    verification,
                    artifact_hash,
                ) in session8_experiments
            ],
        )
        session8_record = (
            "SESSION-RESEARCH-008",
            "2026-08-26T07:33:51.303+08:00",
            "2026-08-26T08:39:27.505+08:00",
            "Integrated the complete arbitrary-field fixed-n three-layer classification, ambient Krull--Schmidt, and cancellation theorem for every m>=3,n>=2; closed the m=2 boundary for every fixed n using the complete signed parameter system and reduced three-colored homology datum; verified the F2 (3,3) finite window and the m=2 scalar seven/eight-orbit tables through independent primary/literal implementations; and updated Q002 to record that all fixed three-layer families {m,nm-1,nm}, m>=2,n>=2, are solved while general weighted support remains open. The quantifier boundary is explicit: ambient enlarges only factor search, all cancellation operands stay in one fixed-n family, and old normal-form failure is not a cancellation failure. Final independent root audit repaired one P2 synchronization omission in Section 12 so its open queue now names all complete fixed-(m,n) three-layer families rather than only {m,2m-1,2m}.",
            json.dumps(
                [
                    "CodexAIGC.10_session_008_summary.zh-CN.md",
                    "CodexAIGC.01_research_ledger.md",
                    "CodexAIGC.02_classification_theorems.md",
                    "CodexAIGC.README.md",
                    "CodexAIGC.weighted_three_layer_nm/CodexAIGC.manifest.json",
                    "CodexAIGC.weighted_three_layer_nm/CodexAIGC.weighted_three_layer_nm_certificate.json",
                    "CodexAIGC.weighted_three_layer_nm/CodexAIGC.three_layer_n3_results.json",
                    "CodexAIGC.weighted_three_layer_nm/CodexAIGC.three_layer_n3_literal_certificate.json",
                    "CodexAIGC.m2_three_layer_boundary/CodexAIGC.manifest.json",
                    "CodexAIGC.m2_three_layer_boundary/CodexAIGC.m2_three_layer_boundary_certificate.json",
                    "CodexAIGC.m2_three_layer_boundary/CodexAIGC.m2_boundary_results.json",
                    "CodexAIGC.m2_three_layer_boundary/CodexAIGC.m2_boundary_literal_certificate.json",
                ]
            ),
            json.dumps(
                [
                    "Decide weighted cancellation or Krull--Schmidt for general supports beyond the standard, linearizable, generator-separated, and complete fixed-n three-layer families.",
                    "Classify higher-dimensional reduced three-colored data over finite and infinite fields, including stabilizers and quotient geometry.",
                    "Construct the global rank-zero quotient stack and its coarse or good moduli.",
                    "Extend the arbitrary-letter F2 Lean theorem to arbitrary base rings, Koszul signs, a quotient tensor universal property, and the finite 80-orbit quotient.",
                ]
            ),
        )
        connection.execute(
            """
            INSERT OR IGNORE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            session8_record,
        )
        connection.execute(
            """
            UPDATE sessions
            SET started_at=?,
                ended_at=?,
                summary=?,
                artifacts=?,
                unresolved=?
            WHERE session_id=?
            """,
            (
                session8_record[1],
                session8_record[2],
                session8_record[3],
                session8_record[4],
                session8_record[5],
                session8_record[0],
            ),
        )
        session9_results = [
            (
                "R047",
                "Historical small-characteristic rank-zero inertia result; full-DG group layer superseded",
                "R047's characteristic-two and characteristic-three effective H-stabilizer equations and group-scheme tables remain valid, and its central K split is valid for the translation-rigidified linear group G0. Its former identification of G0 with the full DG automorphism group, its product full-stabilizer formula, and its product formula for the full quotient stack are superseded by R052.",
                "superseded",
                5,
                5,
                "Historical record. Use R047 only for the retained effective H-inertia tables and the G0 linear rigidification. Do not cite its former full-DG central/product statement.",
                "The v2 repair in CodexAIGC.smallchar_rankzero_inertia restores T2=G_a^4, records K-weight -1, N=T2 semidirect K, and the relative B(N)-gerbe. The former theorem SHA256 was 41dbae52dd6a7424dad323a512e038d41cb1fe11f3331bbd93e298bceffc3239.",
            ),
            (
                "R050",
                "Arbitrary-coefficient Koszul sparse derivation in Lean",
                "For any letter type with Bool parity or natural degrees through natParity and an explicit [DecidableEq Letter] instance, any explicit CoeffRing R, and any odd-homogeneous finite sparse generator map, the recursive Koszul derivation satisfies signed word and coefficientwise polynomial Leibniz rules. Coefficientwise d^2(uv)=d^2(u)v+u d^2(v), and square-zero on generators implies square-zero on every word and finite sparse polynomial. For an otherwise arbitrary letter type, the equality instance may be supplied in a classical section by Classical.decEq Letter.",
                "verified",
                5,
                5,
                "Finite sparse-word model with coefficientwise equality, explicit CoeffRing hypotheses, decidable letter equality, and odd homogeneity. No quotient tensor-algebra type, categorical universal property, DG category, infinite series, Mathlib ring hierarchy, or 80-orbit theorem.",
                "Lean 4.31.0 two-stage quoted-import PASS in CodexAIGC.lean_koszul_arbitrary. The frozen SquareZeroOnGenerators, d2Word_zero_of_squareZeroOnGenerators, and d2Poly_zero_of_squareZeroOnGenerators signatures explicitly carry [DecidableEq Letter]; Classical.decEq Letter is the documented classical supplier. Manifest SHA256 f2c5ce1feef2ef76968bd2c51ba661ced8bcd866d8ffaa55d168b96fdcb4f5a4.",
            ),
            (
                "R051",
                "Isolated Rethlas Session-8 workflow and reduced-tensor audit",
                "The isolated Rethlas repository workflow SHA-bound and independently verified the frozen R048 and R049 statements and proofs with four accepted correct verdicts, zero critical errors, and zero gaps. TeX-unclean generated output was excluded and clean reruns were accepted. Four exact F2 reduced-tensor windows also have zero Krull-Schmidt atom-multiset ambiguities.",
                "verified",
                4,
                4,
                "Rethlas is the repository generation/verification workflow configured with gpt-5.6-sol at maximum reasoning effort, not a standalone model. Finite reduced-tensor counts are regression evidence only.",
                "Final isolated audit ACCEPT with P0=P1=P2=P3=0; manifest SHA256 1398ee6e2ff0d4c69bfb46aa528d643df0815ccea4d5abec9dcf6366b57acdf0.",
            ),
            (
                "R052",
                "Correct full-DG rank-zero group layers and small-characteristic inertia",
                "For X=Gamma^3(V), distinguish effective H, translation-rigidified G0=GL(V) x G_m, and full Gtilde=T2 semidirect G0 with T2=V tensor V=G_a^4. K={(tI,t^-3)} acts on T2 with weight -1, so N=T2 semidirect K is noncentral and [X/Gtilde] -> [X/H] is a relative B(N)-gerbe. Full stabilizers are T2 semidirect (K direct-product Stab_H). The effective characteristic-two and characteristic-three inertia tables remain valid. The full affine stack is neither good nor adequate, and every nonempty full semistable stack is not good.",
                "proved",
                5,
                5,
                "Pointwise rank-zero inertia and exact full-group layers. This package leaves adequate-moduli status of every full semistable open as an open boundary; R053 supplies the stronger semistable non-adequacy proof.",
                "Primary and independent v2 replays PASS; theorem SHA256 bcd59eb251260847bcb84dc7b3f8fbca7c1c687f5bed910e901d824216afc883; manifest SHA256 6d94e0251154ee2a42c3e81b7ccb08d37c48aa397ae190cd6db76f6645a46653.",
            ),
            (
                "R053",
                "Rank-zero affine and projective moduli boundary",
                "For every field, k[X]^H=k for X=Gamma^3(k^2). Effective H and translation-rigidified G0 affine quotients are good exactly in characteristic zero and adequate in every characteristic; full-DG affine and semistable stacks are never good or adequate. None has a locally separated algebraic-space coarse moduli space. The punctured effective stack is [P(X)/PGL2]. The SL2 invariant rings are k[Delta], k[J] with Delta=J^2 in characteristic two, and k[F] in characteristic three; every corresponding Proj is one point while stack inertia and arithmetic strict-orbit splitting remain.",
                "proved",
                5,
                5,
                "The coarse nonexistence result is restricted to locally separated targets. No unrestricted non-locally-separated coarse nonexistence or global unstable-stratum gluing theorem is claimed.",
                "All-degree generic-fiber and faithfully-flat descent proof, fppf homogeneous-space proof, exact symbolic and finite regressions, and four primary-source audits in CodexAIGC.q005_affine_moduli; manifest SHA256 764931e2320426c582ae8e239f11d5704429e2956709e27118392c9300f9c0ee.",
            ),
            (
                "R054",
                "An 83-profile general weighted cancellation window over F2",
                "In the frozen F2 window consisting of weights 2..5 with at most four generators and at most 16 parameter bits, together with profiles having exactly one degree-one generator, at most three generators, and at most 20 bits, there are 83 nonempty profiles, 1233732 raw derivations, 87647 square-zero differentials, and 7181 strict orbits. All 739 decomposition witnesses give unique atomic multisets, and all 910 fixed-common-factor maps on 1458 source evaluations are injective.",
                "verified",
                4,
                4,
                "Strict DG isomorphism over F2 and the complete triangular graded automorphism group. Profile (2,2,2,5), other profiles outside the exact window, other fields, and weaker equivalences are excluded. This is a bounded theorem, not general weighted cancellation.",
                "6687 atomic and 494 decomposable orbits; 767 proper-subprofile closure checks; zero ambiguity/collision; every orbit, witness, and map row independently verified; final audit ACCEPT with P0=P1=P2=P3=0; manifest SHA256 f503905d15e90bd14ce8cc0834a97580426ded932be664b9b9ca17bef90e2c56.",
            ),
            (
                "Q002",
                "Weighted coproduct cancellation",
                "Determine whether arbitrary weighted tensor-DG isoclass monoids satisfy cancellation or Krull-Schmidt unique factorization outside the proved standard, linearizable, generator-separated, and all fixed three-layer families {m,nm-1,nm}, m>=2, n>=2.",
                "question",
                4,
                4,
                "The proved theorems are factor-closed and keep all cancellation operands in one stated family. R054 quantifies only over its frozen profile splits and fixed in-window common factors.",
                "R051 independently re-verifies R048/R049 and adds finite reduced-tensor evidence. R054 exhausts 83 nonempty F2 profiles with zero atom ambiguity and zero collision in 910 stabilization maps; no general inference is made.",
            ),
            (
                "Q003",
                "Package the Lean tensor-algebra and orbit theorems",
                "Construct a quotient tensor-algebra object with its categorical universal property, formalize graded DG morphisms and ambient conjugation, integrate with a standard ring hierarchy and full integer grading, and add the finite 80-orbit certificate. The arbitrary-coefficient finite sparse Koszul derivation and square-zero propagation are complete by R050.",
                "question",
                4,
                5,
                "R050 uses explicit CoeffRing hypotheses, Bool parity or natParity, and coefficientwise semantics on finite sparse lists; it does not construct the quotient tensor algebra or DG category.",
                "R044 supplies the F2 arbitrary-letter theorem and exact specialization; R050 supplies arbitrary-coefficient Koszul signs in the raw sparse model. Quotient, categorical, ambient-action, and orbit packaging remain open.",
            ),
            (
                "Q004",
                "Imperfect small-characteristic rank-zero strict orbits and inertia",
                "The strict k-point rank-zero orbit classification and the corrected effective, translation-rigidified, and full-DG stabilizer group schemes at every displayed characteristic-two and characteristic-three strict normal form are complete.",
                "verified",
                4,
                5,
                "R040/R041 give strict orbit sets. R052 restores quadratic translations, retains the effective H tables from historical R047, and gives the correct full inertia. Remaining global quotient geometry is separated as Q005.",
                "Final independently audited packages CodexAIGC.arbitrary_char2_rankzero, CodexAIGC.imperfect_char3_rankzero, and corrected v2 CodexAIGC.smallchar_rankzero_inertia.",
            ),
            (
                "Q005",
                "Remaining global rank-zero moduli problems",
                "Complete the remaining global rank-zero moduli problems beyond R052/R053: decide whether an unrestricted non-locally-separated coarse target exists, construct the best adequate/good gluing across unstable strata, classify the imperfect-characteristic-three nonrational stabilizer-gerbe descent forms, and relate quotient-stack strata functorially to DG coproduct decomposition.",
                "question",
                4,
                5,
                "R052 gives the correct H/G0/Gtilde group layers and relative B(N)-gerbe. R053 proves the affine and semistable good/adequate boundaries, all affine and projective invariants, and nonexistence of locally separated coarse spaces. Strict k-orbits remain complete by R040/R041.",
                "Open only for unrestricted non-locally-separated coarse targets, unstable gluing, nonrational characteristic-three gerbe descent, and coproduct compatibility; four primary papers are fully read in CodexAIGC.q005_affine_moduli.",
            ),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO results
                (result_id, title, statement, status, importance, relevance,
                 assumptions, evidence)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            session9_results,
        )
        connection.executemany(
            """
            UPDATE results
            SET title=?,
                statement=?,
                status=?,
                importance=?,
                relevance=?,
                assumptions=?,
                evidence=?,
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id=?
            """,
            [
                (
                    title,
                    statement,
                    status,
                    importance,
                    relevance,
                    assumptions,
                    evidence,
                    result_id,
                )
                for (
                    result_id,
                    title,
                    statement,
                    status,
                    importance,
                    relevance,
                    assumptions,
                    evidence,
                ) in session9_results
            ],
        )
        connection.execute(
            """
            UPDATE OR REPLACE dependencies
            SET relation='historical effective-inertia record later corrected and completed by R052 for'
            WHERE source_result_id='R047'
              AND target_result_id='Q004'
              AND relation='pointwise small-characteristic inertia completed for'
            """
        )
        connection.execute(
            """
            UPDATE OR REPLACE dependencies
            SET relation='historical rigidified-linear split corrected before use in'
            WHERE source_result_id='R047'
              AND target_result_id='Q005'
              AND relation='pointwise inertia and stack-kernel prerequisite for'
            """
        )
        session9_dependencies = [
            ("R044", "R050", "F2 arbitrary-letter theorem generalized with Koszul signs and arbitrary coefficient interface by"),
            ("R050", "Q003", "arbitrary-coefficient finite sparse derivation portion completed for"),
            ("R048", "R051", "frozen theorem and proof independently Rethlas-audited by"),
            ("R049", "R051", "frozen theorem and proof independently Rethlas-audited by"),
            ("R051", "Q002", "independent workflow and finite reduced-tensor evidence informs"),
            ("R002", "R052", "quadratic translation subgroup restored stack-theoretically by"),
            ("R047", "R052", "effective inertia retained but former full-DG central/product layer superseded by"),
            ("R052", "Q004", "corrected full-DG layer and retained pointwise inertia complete"),
            ("R037", "R053", "rank-zero geometric orbit strata and homogeneous fibers used by"),
            ("R040", "R053", "characteristic-not-three arithmetic orbit splitting contrasted with GIT by"),
            ("R041", "R053", "characteristic-three arithmetic orbit splitting contrasted with GIT by"),
            ("R052", "R053", "correct full-group and stabilizer layers used and semistable adequacy boundary strengthened by"),
            ("R053", "Q005", "affine projective and locally-separated coarse subproblems solved within"),
            ("R008", "R054", "coproduct block-sum and indecomposable-quotient operation used by"),
            ("R021", "R054", "complete triangular weighted orbit framework exhaustively instantiated by"),
            ("R054", "Q002", "bounded negative counterexample search informs"),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO dependencies
                (source_result_id, target_result_id, relation)
            VALUES (?, ?, ?)
            """,
            session9_dependencies,
        )
        q005_papers = [
            (
                "Good moduli spaces for Artin stacks",
                "already_read",
                ["Jarod Alper"],
                "0804.2242v3",
                "2009-10-19",
                "algebraic geometry; moduli; invariant theory",
                "https://doi.org/10.5802/aif.2833",
                "CodexAIGC.q005_affine_moduli/CodexAIGC.literature/CodexAIGC.Alper_good_moduli_0804.2242v3.pdf",
                "success on 2026-08-26",
                "Q005 primary-source search",
                [],
                "Definition 4.1; Theorem 4.16; Theorem 6.6; Definition 12.1; Theorem 12.15; Theorem 13.2. Example 12.4 is not used for an all-positive-characteristic GL2 claim.",
            ),
            (
                "Adequate moduli spaces and geometrically reductive group schemes",
                "already_read",
                ["Jarod Alper"],
                "1005.2398v3",
                "2026-03-22",
                "algebraic geometry; adequate moduli; geometric reductivity",
                "https://doi.org/10.14231/AG-2014-022",
                "CodexAIGC.q005_affine_moduli/CodexAIGC.literature/CodexAIGC.Alper_adequate_moduli_1005.2398v3.pdf",
                "success on 2026-08-26",
                "Q005 primary-source search",
                [],
                "Definition 5.1.1; Theorems 5.3.1, 7.2.1, 9.1.4, 9.4.1 and 9.7.6; Section 9.1 states the Nagata classification over fields.",
            ),
            (
                "Tame stacks in positive characteristic",
                "already_read",
                ["Dan Abramovich", "Martin Olsson", "Angelo Vistoli"],
                "math/0703310v1",
                "2007-03-11",
                "algebraic geometry; tame stacks; finite group schemes",
                "https://doi.org/10.5802/aif.2378",
                "CodexAIGC.q005_affine_moduli/CodexAIGC.literature/CodexAIGC.AOV_tame_stacks_math.0703310v1.pdf",
                "success on 2026-08-26",
                "Q005 characteristic-three stabilizer search",
                [],
                "Definition 2.9, Proposition 2.10 and Theorem 2.19 classify finite flat linearly reductive group schemes via locally well-split geometric fibers; relevant PDF pages 9-14.",
            ),
            (
                "Corrigendum to Tame stacks in positive characteristic",
                "already_read",
                ["Dan Abramovich", "Martin Olsson", "Angelo Vistoli"],
                "",
                "2014",
                "algebraic geometry; tame stacks; corrigendum",
                "https://doi.org/10.5802/aif.2869",
                "CodexAIGC.q005_affine_moduli/CodexAIGC.literature/CodexAIGC.AOV_corrigendum_10.5802_aif.2869.pdf",
                "official Numdam PDF success on 2026-08-26",
                "Q005 primary-source correction audit",
                [],
                "Discards the Lie-algebra second proof of Lemma 2.14 and replaces one paragraph in Proposition 3.6; does not change Definition 2.9, Proposition 2.10 or Theorem 2.19 used by Q005.",
            ),
        ]
        connection.executemany(
            """
            INSERT OR REPLACE INTO papers
                (title, status, authors, arxiv_id, year_or_version_date,
                 subject_area, source_url, local_path, download_attempts,
                 found_from, cited_by_read_papers, related, updated_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, CURRENT_TIMESTAMP)
            """,
            [
                (
                    title,
                    status,
                    json.dumps(authors, ensure_ascii=False),
                    arxiv_id,
                    year_or_version_date,
                    subject_area,
                    source_url,
                    local_path,
                    download_attempts,
                    found_from,
                    json.dumps(cited_by_read_papers, ensure_ascii=False),
                    related,
                )
                for (
                    title,
                    status,
                    authors,
                    arxiv_id,
                    year_or_version_date,
                    subject_area,
                    source_url,
                    local_path,
                    download_attempts,
                    found_from,
                    cited_by_read_papers,
                    related,
                ) in q005_papers
            ],
        )
        session9_experiments = [
            (
                "EXP-LEAN-KOSZUL-ARBITRARY",
                "Formalize the arbitrary-coefficient finite sparse odd Koszul derivation, signed Leibniz identities, and generatorwise-to-global square-zero propagation.",
                "Lean 4.31.0; arbitrary explicit CoeffRing; Bool parity or natParity; finite coefficientwise sparse-word semantics; no quotient tensor algebra.",
                "CodexAIGC.lean_koszul_arbitrary/CodexAIGC.KoszulSparseDerivation.lean",
                "CodexAIGC.lean_koszul_arbitrary/CodexAIGC.manifest.json",
                "completed",
                "Two-stage quoted-import PASS; exact #print axioms recorded; no project-defined axiom, sorry, admit, unsafe, or Mathlib dependency.",
                "f2c5ce1feef2ef76968bd2c51ba661ced8bcd866d8ffaa55d168b96fdcb4f5a4",
            ),
            (
                "EXP-RETHLAS-SESSION8-WORKFLOW-AUDIT",
                "Audit the isolated Rethlas generation/verification workflow for frozen R048/R049 source proofs and clean generated blueprints.",
                "Repository workflow configured with gpt-5.6-sol at maximum reasoning effort; complete statement/proof/verification SHA binding; engineering failures and TeX-unclean output excluded.",
                "../CodexAIGC.RethlasSession8Audit/CodexAIGC.rethlas_session8_audit_report.zh-CN.md",
                "../CodexAIGC.RethlasSession8Audit/CodexAIGC.rethlas_session8_audit_certificate.json",
                "completed",
                "ACCEPT P0=P1=P2=P3=0; four valid correct verdicts with zero critical errors/gaps; generation and verifier output contracts correctly distinguished.",
                "41c5c3b68d0c866ef5cb74b3d6288dabb609ced1e8e4650472de9e55de0ec027",
            ),
            (
                "EXP-RETHLAS-REDUCED-TENSOR-F2-ORDER2-DIM3",
                "Enumerate order-two reduced tensors over F2 with dim X=3 and distinguish injective image-rank from full fixed dim K=2 counts.",
                "Strict tensor orbits; injective rank-two layer versus rank 0/1/2 fixed-domain union; finite stress evidence only.",
                "../CodexAIGC.RethlasDGFreeClassification/agents/generation/scripts/CodexAIGC.audit_reduced_tensors_f2.py",
                "../CodexAIGC.RethlasSession8Audit/CodexAIGC.reduced_tensor_f2_order2_dim3.json",
                "completed",
                "Injective 322/14 orbit/decomposable count; fixed-domain 334/26; zero atom-multiset ambiguity in both scopes.",
                "2acf187677b1971e8f2c7dcfc18a2b06ed9f32ea9a260cb1c0294d11c039743e",
            ),
            (
                "EXP-RETHLAS-REDUCED-TENSOR-F2-ORDER3-DIM2",
                "Enumerate order-three reduced tensors over F2 with dim X=2 and distinguish injective image-rank from full fixed dim K=2 counts.",
                "Strict tensor orbits; injective rank-two layer versus rank 0/1/2 fixed-domain union; finite stress evidence only.",
                "../CodexAIGC.RethlasDGFreeClassification/agents/generation/scripts/CodexAIGC.audit_reduced_tensors_f2.py",
                "../CodexAIGC.RethlasSession8Audit/CodexAIGC.reduced_tensor_f2_order3_dim2.json",
                "completed",
                "Injective 1884/1 orbit/decomposable count; fixed-domain 1936/53; zero atom-multiset ambiguity in both scopes.",
                "3f1decbb91adc9c5f23789eaf9c24e159ae176b986a29d6a62d0b6683b49aed9",
            ),
            (
                "EXP-SMALLCHAR-RANKZERO-INERTIA-V2-PRIMARY",
                "Verify the corrected H, G0, and full-DG rank-zero group layers and all small-characteristic stabilizer equations.",
                "Arbitrary test rings for group-scheme equations; T2=G_a^4 restored; K-weight -1 and relative B(N)-gerbe retained.",
                "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.verify_smallchar_rankzero_inertia.py",
                "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.smallchar_rankzero_inertia_certificate.json",
                "completed",
                "Primary check-only PASS; corrected full group, effective tables, Lie dimensions, ranks, and manifest bindings all agree.",
                "011b0cdcc1eac0bc1a3d68009f4822f60b199cc452ee4ac57fb6aa352c041f81",
            ),
            (
                "EXP-SMALLCHAR-RANKZERO-INERTIA-V2-INDEPENDENT",
                "Independently verify the corrected full-DG rank-zero inertia without importing the primary verifier.",
                "Independent symbolic and finite-field implementation; full semidirect group layer and retained effective normal forms.",
                "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.verify_smallchar_rankzero_inertia_independent.py",
                "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.smallchar_rankzero_inertia_certificate.json",
                "completed",
                "Independent check-only PASS against the same frozen v2 certificate and all source hashes.",
                "011b0cdcc1eac0bc1a3d68009f4822f60b199cc452ee4ac57fb6aa352c041f81",
            ),
            (
                "EXP-Q005-AFFINE-PROJECTIVE-MODULI",
                "Verify the effective, rigidified, and full-DG affine/projective moduli boundary and its small-characteristic invariants.",
                "Arbitrary-field theorem; group-scheme symbolic identities, finite-degree invariant regressions, F2/F3 projective orbit checks, and four primary-source audits.",
                "CodexAIGC.q005_affine_moduli/CodexAIGC.verify_q005_affine_moduli.py",
                "CodexAIGC.q005_affine_moduli/CodexAIGC.q005_affine_moduli_certificate.json",
                "completed",
                "Check-only PASS: full invariant identities, bounded regressions, literature hashes, local-path snapshot, TeX/UTF8 QA, and manifest bindings.",
                "128eee0b86456e76e2df20345bec01f8316fee380671816c2333548f3aa4a8f7",
            ),
            (
                "EXP-GENERAL-CANCELLATION-WINDOW-PRIMARY",
                "Exhaust the frozen 83-profile F2 window under full triangular groups and test recursive coproduct factorization and fixed-common-factor cancellation.",
                "Weights 2..5 with <=4 generators and <=16 bits, plus exactly one degree-one generator with <=3 total and <=20 bits; strict DG isomorphism only.",
                "CodexAIGC.general_cancellation_counterexample/CodexAIGC.enumerate_general_cancellation.py",
                "CodexAIGC.general_cancellation_counterexample/CodexAIGC.general_cancellation_certificate.json",
                "completed",
                "PASS: 83 profiles, 1233732 raw, 87647 square-zero, 7181 orbits, 6687/494 atomic/decomposable, 739 witnesses, 910 maps, 1458 evaluations, zero ambiguity/collision.",
                "5124b5387ede8ed65cf228a8ffedd1cf5af2c222ad1eeba577e7cab2112fdd45",
            ),
            (
                "EXP-GENERAL-CANCELLATION-WINDOW-INDEPENDENT",
                "Independently verify every orbit record, decomposition witness, and stabilization row in the frozen general F2 window.",
                "No import of the primary implementation; literal frozenset words, direct full triangular-group enumeration, canonical JSON round-trip hashes.",
                "CodexAIGC.general_cancellation_counterexample/CodexAIGC.verify_general_cancellation_independent.py",
                "CodexAIGC.general_cancellation_counterexample/CodexAIGC.general_cancellation_independent_certificate.json",
                "completed",
                "Independent PASS on all 7181 nonempty orbit rows, 739 witness rows, 910 maps, 1458 evaluations, and 767 proper-subprofile closure checks; final audit ACCEPT P0-P3=0.",
                "3d49b6f8f8fc3b1931d891587c6441d9a98bc764005b1aaf533862ad04dcc7b9",
            ),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO experiments
                (experiment_id, objective, convention, implementation_path,
                 result_path, status, verification, artifact_hash)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            session9_experiments,
        )
        connection.executemany(
            """
            UPDATE experiments
            SET objective=?,
                convention=?,
                implementation_path=?,
                result_path=?,
                status=?,
                verification=?,
                artifact_hash=?,
                updated_at=CURRENT_TIMESTAMP
            WHERE experiment_id=?
            """,
            [
                (
                    objective,
                    convention,
                    implementation_path,
                    result_path,
                    status,
                    verification,
                    artifact_hash,
                    experiment_id,
                )
                for (
                    experiment_id,
                    objective,
                    convention,
                    implementation_path,
                    result_path,
                    status,
                    verification,
                    artifact_hash,
                ) in session9_experiments
            ],
        )
        session9_record = (
            "SESSION-RESEARCH-009",
            "2026-08-26T10:10:00.000+08:00",
            "2026-08-26T11:21:07.653+08:00",
            "Integrated the arbitrary-coefficient Koszul sparse derivation theorem in Lean; preserved R047 as a superseded historical full-group claim while restoring the quadratic-translation subgroup and correct full-DG inertia in R052; proved the Q005 effective, rigidified, and full-DG affine/projective moduli boundaries in R053; recorded four valid SHA-bound Rethlas Session-8 verdicts and exact reduced-tensor pressure data in R051; and admitted the independently audited 83-profile F2 general cancellation window R054 without extrapolating beyond its frozen quantifiers. Added four fully read primary moduli papers with root-resolvable local paths and synchronized Q002, Q003, Q004, and Q005. Final root audit explicitly restored the [DecidableEq Letter] hypothesis, with Classical.decEq Letter as the classical supplier, and corrected the full-stack locally-separated coarse proof to descend algebraic-space morphisms uniquely along the relative B(N)-gerbe before using the effective H-stack obstruction, rather than applying adequate-moduli universality to the nonadequate full stack.",
            json.dumps(
                [
                    "CodexAIGC.11_session_009_summary.zh-CN.md",
                    "CodexAIGC.01_research_ledger.md",
                    "CodexAIGC.02_classification_theorems.md",
                    "CodexAIGC.README.md",
                    "CodexAIGC.lean_koszul_arbitrary/CodexAIGC.KoszulSparseDerivation.lean",
                    "CodexAIGC.lean_koszul_arbitrary/CodexAIGC.KoszulSparseDerivationAudit.lean",
                    "CodexAIGC.lean_koszul_arbitrary/CodexAIGC.README.md",
                    "CodexAIGC.lean_koszul_arbitrary/CodexAIGC.manifest.json",
                    "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.smallchar_rankzero_inertia_theorem.zh-CN.md",
                    "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.smallchar_rankzero_inertia_certificate.json",
                    "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.verify_smallchar_rankzero_inertia.py",
                    "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.verify_smallchar_rankzero_inertia_independent.py",
                    "CodexAIGC.smallchar_rankzero_inertia/CodexAIGC.manifest.json",
                    "CodexAIGC.q005_affine_moduli/CodexAIGC.q005_affine_moduli_theorem.zh-CN.md",
                    "CodexAIGC.q005_affine_moduli/CodexAIGC.q005_literature_notes.zh-CN.md",
                    "CodexAIGC.q005_affine_moduli/CodexAIGC.q005_affine_moduli_certificate.json",
                    "CodexAIGC.q005_affine_moduli/CodexAIGC.verify_q005_affine_moduli.py",
                    "CodexAIGC.q005_affine_moduli/CodexAIGC.manifest.json",
                    "CodexAIGC.q005_affine_moduli/CodexAIGC.literature/CodexAIGC.research_snapshot.sqlite3",
                    "../CodexAIGC.RethlasSession8Audit/CodexAIGC.rethlas_session8_audit_report.zh-CN.md",
                    "../CodexAIGC.RethlasSession8Audit/CodexAIGC.rethlas_session8_audit_certificate.json",
                    "../CodexAIGC.RethlasSession8Audit/CodexAIGC.reduced_tensor_f2_order2_dim3.json",
                    "../CodexAIGC.RethlasSession8Audit/CodexAIGC.reduced_tensor_f2_order3_dim2.json",
                    "../CodexAIGC.RethlasSession8Audit/CodexAIGC.manifest.json",
                    "CodexAIGC.general_cancellation_counterexample/CodexAIGC.enumerate_general_cancellation.py",
                    "CodexAIGC.general_cancellation_counterexample/CodexAIGC.general_cancellation_certificate.json",
                    "CodexAIGC.general_cancellation_counterexample/CodexAIGC.general_cancellation_independent_certificate.json",
                    "CodexAIGC.general_cancellation_counterexample/CodexAIGC.general_cancellation_window_theorem.zh-CN.md",
                    "CodexAIGC.general_cancellation_counterexample/CodexAIGC.verify_general_cancellation_independent.py",
                    "CodexAIGC.general_cancellation_counterexample/CodexAIGC.manifest.json",
                ]
            ),
            json.dumps(
                [
                    "Decide general weighted cancellation beyond the proved families and the exact R054 window, beginning with (2,2,2,5) and mixed profiles having at least two degree-one generators.",
                    "Construct the quotient tensor algebra, categorical universal property, DG morphism/conjugation layer, standard ring hierarchy integration, and finite 80-orbit Lean certificate for Q003.",
                    "Complete Q005 for unrestricted non-locally-separated coarse targets, unstable-stratum gluing, nonrational characteristic-three gerbe descent, and coproduct compatibility.",
                ]
            ),
        )
        connection.execute(
            """
            INSERT OR IGNORE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            session9_record,
        )
        connection.execute(
            """
            UPDATE sessions
            SET started_at=?,
                ended_at=?,
                summary=?,
                artifacts=?,
                unresolved=?
            WHERE session_id=?
            """,
            (
                session9_record[1],
                session9_record[2],
                session9_record[3],
                session9_record[4],
                session9_record[5],
                session9_record[0],
            ),
        )
        session10_results = [
            (
                "R055",
                "Complete F2 profile (2,2,2,5) tensor-orbit census",
                "For profile (2,2,2,5) over F2, every differential is d(V)=0 and d(z)=tau in V^(tensor 3), every one of the 2^27 tensors is square-zero, and strict isomorphism is the diagonal GL3(F2) orbit relation. There are exactly 801184 strict orbits: 52 coproduct-decomposable and 801132 atomic, classified for decomposition by essential support.",
                "verified",
                5,
                4,
                "Strict degree-preserving DG isomorphism over F2, exactly three degree-two and one degree-five generator. Completeness means an exact census and histograms; no queryable 801184-row representative table is retained. Support {2,5} cancellation was already covered abstractly by R045.",
                "Primary full 2^27 scan and independent 179-subgroup fixed-space reconstruction agree; 59 bounded stabilization evaluations have zero collisions; final audit ACCEPT P0=P1=P2=P3=0; manifest SHA256 072e75553da71ac3b27b5e04c3789489f2d0f11dcb64c3051102f736e4051596.",
            ),
            (
                "R056",
                "Lean quotient tensor algebra and explicit universal property",
                "The coefficientwise setoid on finite sparse free-word polynomials yields TensorQuot with well-defined noncommutative unital ring operations and central scalars. For every explicit NCAlgebra target and generator map there is a unique TensorHom preserving all operations, scalars, and generators. The odd Koszul derivation descends, satisfies Leibniz, and is globally square-zero when square-zero on generators.",
                "verified",
                5,
                5,
                "Lean 4.31 Core, no Mathlib; arbitrary explicit CoeffRing R and explicit [DecidableEq Letter]; explicit NCAlgebra target. No standard FreeAlgebra/TensorAlgebra comparison, DG category, coproduct object, integer-graded category, completion, or 80-orbit theorem.",
                "Two-stage quoted-import replay PASS; no sorry, admit, project axiom, unsafe, or explicit opaque. Kernel dependencies are recorded exactly. Independent audit ACCEPT with P0=P1=P2=0 and linter-only P3 warnings; manifest SHA256 bb541845cb5a8aaf1b98f99666a8bd961b398dd8f6cf0bbfe771548841bd0212.",
            ),
            (
                "R057",
                "Finite-field positive-weight strict DG isomorphism is decidable",
                "Over every finite field, strict degree-preserving DG isomorphism between two given finitely generated connected positive-weight DG tensor algebras with finite coefficient tables is decidable by finite enumeration, invertibility on indecomposables, recursive weight-triangular inversion, and a finite generatorwise DG check.",
                "proved",
                5,
                5,
                "This is strict graded DG isomorphism only. It does not decide stable tame equivalence, quasi-isomorphism, or derived Morita equivalence. Rivera's nonnegative homological connected open problem is not identified with the project's positive cochain class.",
                "The 2026 general semifree undecidability reductions visibly use degree-zero generators. Three papers were read page by page, two were downloaded but remain unread, and Anick 1985 remains download_failed with theorem content only a secondary-source lead. Final literature-boundary audit ACCEPT; manifest SHA256 dec295ec4bf122ed35a5036af0fec240ecdee44818597d7bf5ebe0a8969a7371.",
            ),
            (
                "R058",
                "Unrestricted rank-zero categorical quotient and coarse nonexistence",
                "For X=Gamma^3(k^2), each of [X/H], [X/G0], and [X/Gtilde] has categorical quotient Spec(k) for morphisms to arbitrary algebraic spaces, by a positive-weight relative-Theta contraction. None has any algebraic-space coarse moduli space. Pullback along an fppf gerbe is bijective on algebraic-space-valued Hom, and no algebraic-space map can separate semistable from unstable pieces.",
                "proved",
                5,
                5,
                "The arbitrary-target theorem uses good-moduli universality only for the auxiliary Theta family and then fppf descent; it is not an extrapolation of adequate-moduli universality. The imperfect-characteristic-three part is a descent framework, not an explicit Aut Hopf algebra, cocycle, H1 orbit, or nonneutral H2 table.",
                "Full affine, unstable, and semistable stacks admit no adequate/good moduli map. Forms, pointed strict orbits, and nonneutral gerbes are separated into fppf H1(Aut S), H1(S), and banded nonabelian H2. Final independent audit ACCEPT; manifest SHA256 084b948071b04407135bbfaaaf4babcef7f9f7df09cb8b6a3ea86b052c8234ca.",
            ),
            (
                "Q002",
                "Weighted coproduct cancellation",
                "Determine whether arbitrary weighted tensor-DG isoclass monoids satisfy cancellation or Krull-Schmidt unique factorization outside the proved standard, linearizable, generator-separated, and all fixed three-layer families {m,nm-1,nm}, m>=2, n>=2.",
                "question",
                4,
                4,
                "The proved theorems are factor-closed and keep all cancellation operands in one stated family. R054 and R055 are exact finite-field censuses; R055's support {2,5} is already a generator-separated R045 instance.",
                "R054 exhausts 83 F2 profiles with zero ambiguity/collision. R055 closes the formerly omitted 27-bit (2,2,2,5) census with 52 decomposable and 801132 atomic orbits and zero bounded stabilization collisions, but gives no new general inference beyond R045.",
            ),
            (
                "Q003",
                "Complete standard Lean DG and orbit packaging",
                "Compare the proved explicit quotient/universal-property object with standard Lean FreeAlgebra/TensorAlgebra and morphism interfaces; formalize graded DG morphisms, ambient conjugation, the DG category and coproduct; integrate full integer grading; and add the finite 80-orbit certificate.",
                "question",
                4,
                5,
                "R050 proves raw arbitrary-coefficient finite sparse Koszul propagation. R056 constructs TensorQuot, its explicit NCAlgebra universal property, the descended odd derivation, and global square-zero without Mathlib.",
                "Quotient and explicit categorical universal-property portions are complete. Standard RingHom/AlgHom comparison, DG/category/coproduct structure, completion, full integer grading, ambient-action packaging, and the 80-orbit certificate remain open.",
            ),
            (
                "Q005",
                "Remaining imperfect-characteristic-three descent and coproduct boundary",
                "Explicitly compute Aut(S1), the relevant imperfect-characteristic-three fppf descent cocycles and H1(k,S_T) strict-orbit splittings, determine whether genuinely nonneutral residual gerbes occur, and relate quotient-stack descent strata functorially to DG coproduct decomposition.",
                "question",
                4,
                5,
                "R052 gives the correct H/G0/Gtilde layers and relative B(N)-gerbe. R053 gives invariant and good/adequate boundaries. R058 proves arbitrary-target categorical quotient to a point, excludes every algebraic-space coarse target, and rules out two-point semistable/unstable gluing.",
                "R058 separates forms H1(Aut S), pointed rational orbit torsors H1(S), and nonneutral banded H2 without claiming the missing explicit calculations. Coproduct compatibility also remains open.",
            ),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO results
                (result_id, title, statement, status, importance, relevance,
                 assumptions, evidence)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            session10_results,
        )
        connection.executemany(
            """
            UPDATE results
            SET title=?,
                statement=?,
                status=?,
                importance=?,
                relevance=?,
                assumptions=?,
                evidence=?,
                updated_at=CURRENT_TIMESTAMP
            WHERE result_id=?
            """,
            [
                (
                    title,
                    statement,
                    status,
                    importance,
                    relevance,
                    assumptions,
                    evidence,
                    result_id,
                )
                for (
                    result_id,
                    title,
                    statement,
                    status,
                    importance,
                    relevance,
                    assumptions,
                    evidence,
                ) in session10_results
            ],
        )
        session10_dependencies = [
            ("R008", "R055", "coproduct block-sum and indecomposable-quotient operation used by"),
            ("R021", "R055", "complete triangular weighted orbit framework instantiated exactly by"),
            ("R045", "R055", "generator-separated support factorization theorem abstractly covers"),
            ("R054", "R055", "formerly omitted 27-bit boundary profile exhausted by"),
            ("R055", "Q002", "exact large support census and bounded stabilization evidence informs"),
            ("R050", "R056", "raw arbitrary-coefficient Koszul derivation quotient-completed by"),
            ("R056", "Q003", "explicit quotient and universal-property portions completed for"),
            ("R021", "R057", "finite-profile orbit algorithm strengthened to pairwise strict decidability by"),
            ("R057", "Q002", "strict-isomorphism decidability and weak-equivalence distinction constrain"),
            ("R052", "R058", "correct full group and relative gerbe layer used by"),
            ("R053", "R058", "affine projective and good-adequate boundary strengthened to arbitrary targets by"),
            ("R058", "Q005", "arbitrary-target categorical coarse and gluing subproblems completed within"),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO dependencies
                (source_result_id, target_result_id, relation)
            VALUES (?, ?, ?)
            """,
            session10_dependencies,
        )

        session10_paper_rows = []
        if SEMIFREE_BOUNDARY_PAPERS_JSON.exists():
            semifree_document = json.loads(
                SEMIFREE_BOUNDARY_PAPERS_JSON.read_text(encoding="utf-8")
            )
            for paper in semifree_document["papers"]:
                raw_local_path = paper.get("local_path")
                local_path = ""
                if raw_local_path:
                    local_path = (
                        "CodexAIGC.semifree_undecidability_boundary/"
                        "CodexAIGC.papers/"
                        f"{Path(raw_local_path).name}"
                    )
                subject_area = paper.get("subject_area", "")
                if not isinstance(subject_area, str):
                    subject_area = json.dumps(subject_area, ensure_ascii=False)
                session10_paper_rows.append(
                    (
                        paper["title"],
                        paper["status"],
                        json.dumps(paper.get("authors", []), ensure_ascii=False),
                        paper.get("arxiv_id"),
                        paper.get("year_or_version_date"),
                        subject_area,
                        paper.get("source_url"),
                        local_path,
                        json.dumps(
                            paper.get("download_attempts", ""),
                            ensure_ascii=False,
                        ),
                        paper.get("found_from", ""),
                        json.dumps(
                            paper.get("cited_by_read_papers", []),
                            ensure_ascii=False,
                        ),
                        paper.get("related", ""),
                    )
                )
        if Q005_FRONTIER2_PAPERS_JSON.exists():
            q005_frontier_document = json.loads(
                Q005_FRONTIER2_PAPERS_JSON.read_text(encoding="utf-8")
            )
            for paper in q005_frontier_document.values():
                local_pdf = paper.get("local_pdf")
                local_path = ""
                if local_pdf:
                    local_path = f"CodexAIGC.q005_frontier2/{local_pdf}"
                subject_parts = [paper.get("type", "")]
                if paper.get("journal"):
                    subject_parts.append(paper["journal"])
                session10_paper_rows.append(
                    (
                        paper["title"],
                        paper["status"],
                        json.dumps(paper.get("authors", []), ensure_ascii=False),
                        paper.get("arxiv"),
                        paper.get("year_or_version_date"),
                        "; ".join(part for part in subject_parts if part),
                        paper.get("source_url") or paper.get("primary_url"),
                        local_path,
                        f"frozen frontier package; {paper.get('read_depth', '')}",
                        "Q005 frontier2 primary-source and descent search",
                        "[]",
                        paper.get("related", ""),
                    )
                )
        if session10_paper_rows:
            connection.executemany(
                """
                INSERT OR REPLACE INTO papers
                    (title, status, authors, arxiv_id, year_or_version_date,
                     subject_area, source_url, local_path, download_attempts,
                     found_from, cited_by_read_papers, related, updated_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, CURRENT_TIMESTAMP)
                """,
                session10_paper_rows,
            )

        session10_experiments = [
            (
                "EXP-F2-2225-TENSOR-ORBITS-PRIMARY",
                "Exhaust all cubic tensors for F2 profile (2,2,2,5) and compute strict orbit, stabilizer, essential-support, factorization, and bounded stabilization data.",
                "Strict degree-preserving DG isomorphism; complete GL3(F2) diagonal action on 2^27 tensors; census and histograms, not a retained representative catalogue.",
                "CodexAIGC.f2_2225_tensor_orbits/CodexAIGC.enumerate_f2_2225.cs",
                "CodexAIGC.f2_2225_tensor_orbits/CodexAIGC.f2_2225_tensor_orbits_certificate.json",
                "completed",
                "PASS: 134217728 square-zero tensors, 801184 orbits, 52 decomposable, 801132 atomic, complete histograms and zero bounded stabilization collision.",
                "072e75553da71ac3b27b5e04c3789489f2d0f11dcb64c3051102f736e4051596",
            ),
            (
                "EXP-F2-2225-TENSOR-ORBITS-INDEPENDENT",
                "Independently reconstruct the complete F2 (2,2,2,5) orbit and support census without importing the primary exhaustive implementation.",
                "Generate GL3(F2), all 179 subgroups, fixed-space dimensions and subgroup-poset inversion; directly verify the support-two layer and manifest bindings.",
                "CodexAIGC.f2_2225_tensor_orbits/CodexAIGC.verify_f2_2225_independent.py",
                "CodexAIGC.f2_2225_tensor_orbits/CodexAIGC.f2_2225_tensor_orbits_certificate.json",
                "completed",
                "Independent PASS and final audit ACCEPT P0=P1=P2=P3=0; exact orbit-size/stabilizer/support histograms agree.",
                "072e75553da71ac3b27b5e04c3789489f2d0f11dcb64c3051102f736e4051596",
            ),
            (
                "EXP-LEAN-TENSOR-QUOTIENT",
                "Construct and verify the coefficientwise quotient tensor algebra, explicit noncommutative universal property, descended odd derivation, and quotient square-zero theorem.",
                "Lean 4.31 Core; arbitrary explicit CoeffRing and [DecidableEq Letter]; explicit NCAlgebra target; no Mathlib.",
                "CodexAIGC.lean_tensor_quotient/CodexAIGC.TensorQuotient.lean",
                "CodexAIGC.lean_tensor_quotient/CodexAIGC.manifest.json",
                "completed",
                "Two-stage quoted-import PASS; no sorry/admit/project axiom/unsafe/opaque; independent audit ACCEPT P0-P2=0 with linter-only P3 warnings.",
                "bb541845cb5a8aaf1b98f99666a8bd961b398dd8f6cf0bbfe771548841bd0212",
            ),
            (
                "EXP-SEMIFREE-DECIDABILITY-BOUNDARY",
                "Prove finite-field positive-weight strict-isomorphism decidability and audit its exact boundary against current semifree stable-tame, quasi-isomorphism, and Morita undecidability literature.",
                "Strict graded DG isomorphism separated from weak/stable equivalences; nonnegative homological separated from positive cochain; paper statuses preserved exactly.",
                "CodexAIGC.semifree_undecidability_boundary/CodexAIGC.verify_decidability_boundary.py",
                "CodexAIGC.semifree_undecidability_boundary/CodexAIGC.certificate.json",
                "completed",
                "PASS: three page-by-page reads, two downloaded-unread papers, one download_failed Anick lead, and all mathematical/status boundaries verified.",
                "dec295ec4bf122ed35a5036af0fec240ecdee44818597d7bf5ebe0a8969a7371",
            ),
            (
                "EXP-Q005-FRONTIER2",
                "Verify the positive-weight relative-Theta categorical theorem, unrestricted coarse nonexistence, gerbe Hom descent, moduli/gluing boundary, and imperfect-characteristic-three descent framework.",
                "Arbitrary algebraic-space targets; H/G0/full group layers; C-part explicitly limited to a cohomological framework without complete cocycle tables.",
                "CodexAIGC.q005_frontier2/CodexAIGC.verify_frontier2.py",
                "CodexAIGC.q005_frontier2/CodexAIGC.frontier2_certificate.json",
                "completed",
                "Strict verifier PASS; 12 saved primary PDFs, exact claim-source matrix and manifest bindings; final independent audit ACCEPT.",
                "084b948071b04407135bbfaaaf4babcef7f9f7df09cb8b6a3ea86b052c8234ca",
            ),
            (
                "EXP-ANICK-CONNECTED-BRIDGE-AUDIT",
                "Audit legal full-text access and the exact logical bridge from Anick's loop-space undecidability theorem to connected semifree associative-DGA quasi-isomorphism or Morita undecidability.",
                "No access-control bypass; primary/secondary evidence grades separated; effective-model, quasi-isomorphism-reflection, and Morita-reflection gaps kept explicit.",
                "CodexAIGC.anick1985_connected_bridge/CodexAIGC.verify.ps1",
                "CodexAIGC.anick1985_connected_bridge/CodexAIGC.manifest.sha256",
                "completed",
                "PASS on the final local package: the connected associative-DGA bridge remains OPEN and no restricted Anick full text is claimed as read.",
                "c9d8c8e4838acf77b2611e0f4c160a356c0613f25758ec8eac7e8505ed27bb02",
            ),
            (
                "EXP-RETHLAS-SESSION10-F2-SOURCE",
                "Run the Rethlas repository verifier on the frozen F2 profile (2,2,2,5) theorem and proof.",
                "Source-proof run only; gpt-5.6-sol at maximum reasoning effort; exact theorem and manifest SHA binding.",
                "CodexAIGC.rethlas_session10_checkpoint/CodexAIGC.f2_frozen_verifier_response.json",
                "CodexAIGC.rethlas_session10_checkpoint/CodexAIGC.manifest.json",
                "completed",
                "Run 20260826T044523Z_f2cdcd8191f1 returned correct with no critical errors or gaps.",
                "35c0a4f64ab39adefd76aa6cea15b9f04f08324348c577ebf564ca83fa3e1678",
            ),
            (
                "EXP-RETHLAS-SESSION10-Q005-SOURCE",
                "Run the Rethlas repository verifier on the frozen Q005 frontier-2 theorem and proof.",
                "Source-proof run only; imported frozen dependencies were not bundled into the submitted payload; raw negative verdict retained.",
                "CodexAIGC.rethlas_session10_checkpoint/CodexAIGC.q005_frozen_verifier_response.json",
                "CodexAIGC.rethlas_session10_checkpoint/CodexAIGC.manifest.json",
                "completed",
                "Run 20260826T045854Z_fdfc0fa6c94b returned wrong with two gaps: omitted semistable stabilizer and characteristic-three transporter dependency proofs. The contraction/coarse core was accepted; this run is not a passing R058 certificate.",
                "35c0a4f64ab39adefd76aa6cea15b9f04f08324348c577ebf564ca83fa3e1678",
            ),
        ]
        connection.executemany(
            """
            INSERT OR IGNORE INTO experiments
                (experiment_id, objective, convention, implementation_path,
                 result_path, status, verification, artifact_hash)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            session10_experiments,
        )
        connection.executemany(
            """
            UPDATE experiments
            SET objective=?,
                convention=?,
                implementation_path=?,
                result_path=?,
                status=?,
                verification=?,
                artifact_hash=?,
                updated_at=CURRENT_TIMESTAMP
            WHERE experiment_id=?
            """,
            [
                (
                    objective,
                    convention,
                    implementation_path,
                    result_path,
                    status,
                    verification,
                    artifact_hash,
                    experiment_id,
                )
                for (
                    experiment_id,
                    objective,
                    convention,
                    implementation_path,
                    result_path,
                    status,
                    verification,
                    artifact_hash,
                ) in session10_experiments
            ],
        )
        session10_record = (
            "SESSION-RESEARCH-010",
            "2026-08-26T11:21:08.000+08:00",
            "2026-08-26T16:01:40.422+08:00",
            "Integrated the exact F2 profile (2,2,2,5) 27-bit census R055; completed the explicit quotient tensor algebra, universal property, and descended square-zero odd derivation in Lean as R056; proved finite-field positive-weight strict DG-isomorphism decidability while separating stable-tame/quasi/Morita and homological/cochain grading boundaries in R057; and closed Q005's arbitrary-algebraic-space categorical, coarse, gerbe-Hom, and semistable/unstable gluing subproblems in R058 while retaining the explicit imperfect-characteristic-three descent calculations and coproduct compatibility as open. Imported both paper catalogs by title with root-resolvable paths and exact read/download_failed statuses. Root encoding-hygiene QA restored two missing TeX backslashes before spacing commands in the Session010 tensor-action formula and the historical R047 theorem segment without changing mathematics. A supplementary legal-access audit kept the Anick connected-DGA bridge explicitly open. Rethlas Session10 returned correct on the frozen F2 theorem and wrong on the Q005 theorem as a self-contained payload because two imported frozen computations were omitted; both verdicts are retained verbatim.",
            json.dumps(
                [
                    "CodexAIGC.12_session_010_summary.zh-CN.md",
                    "CodexAIGC.01_research_ledger.md",
                    "CodexAIGC.02_classification_theorems.md",
                    "CodexAIGC.README.md",
                    "CodexAIGC.package_slim.ps1",
                    "CodexAIGC.f2_2225_tensor_orbits/CodexAIGC.f2_2225_tensor_orbits_theorem.zh-CN.md",
                    "CodexAIGC.f2_2225_tensor_orbits/CodexAIGC.f2_2225_tensor_orbits_certificate.json",
                    "CodexAIGC.f2_2225_tensor_orbits/CodexAIGC.manifest.json",
                    "CodexAIGC.lean_tensor_quotient/CodexAIGC.TensorQuotient.lean",
                    "CodexAIGC.lean_tensor_quotient/CodexAIGC.TensorQuotientAudit.lean",
                    "CodexAIGC.lean_tensor_quotient/CodexAIGC.README.md",
                    "CodexAIGC.lean_tensor_quotient/CodexAIGC.manifest.json",
                    "CodexAIGC.semifree_undecidability_boundary/CodexAIGC.decidability_boundary.zh-CN.md",
                    "CodexAIGC.semifree_undecidability_boundary/CodexAIGC.papers.json",
                    "CodexAIGC.semifree_undecidability_boundary/CodexAIGC.certificate.json",
                    "CodexAIGC.semifree_undecidability_boundary/CodexAIGC.manifest.json",
                    "CodexAIGC.q005_frontier2/CodexAIGC.frontier2_theorems.zh-CN.md",
                    "CodexAIGC.q005_frontier2/CodexAIGC.claim_source_matrix.md",
                    "CodexAIGC.q005_frontier2/CodexAIGC.papers.json",
                    "CodexAIGC.q005_frontier2/CodexAIGC.frontier2_certificate.json",
                    "CodexAIGC.q005_frontier2/CodexAIGC.manifest.json",
                    "CodexAIGC.anick1985_connected_bridge/CodexAIGC.README.md",
                    "CodexAIGC.anick1985_connected_bridge/CodexAIGC.theorem_boundary.zh-CN.md",
                    "CodexAIGC.anick1985_connected_bridge/CodexAIGC.manifest.sha256",
                    "CodexAIGC.rethlas_session10_checkpoint/CodexAIGC.README.zh-CN.md",
                    "CodexAIGC.rethlas_session10_checkpoint/CodexAIGC.f2_frozen_verifier_response.json",
                    "CodexAIGC.rethlas_session10_checkpoint/CodexAIGC.q005_frozen_verifier_response.json",
                    "CodexAIGC.rethlas_session10_checkpoint/CodexAIGC.manifest.json",
                ]
            ),
            json.dumps(
                [
                    "Decide general weighted cancellation beyond the proved standard, linearizable, generator-separated, and fixed-three-layer families; the (2,2,2,5) census itself is now complete.",
                    "Compare R056 with standard Lean algebra/category interfaces and add DG morphisms, coproduct, full integer grading, ambient conjugation, and the finite 80-orbit theorem.",
                    "Compute Q005's explicit imperfect-characteristic-three Aut(S1), fppf cocycles, H1 orbit sets, possible nonneutral gerbes, and coproduct functoriality.",
                    "Read the downloaded 1612.04801v5 and 1910.08455v4 papers and obtain Anick 1985 from a legitimate full-text source without promoting secondary theorem descriptions.",
                ]
            ),
        )
        connection.execute(
            """
            INSERT OR IGNORE INTO sessions
                (session_id, started_at, ended_at, summary, artifacts, unresolved)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            session10_record,
        )
        connection.execute(
            """
            UPDATE sessions
            SET started_at=?,
                ended_at=?,
                summary=?,
                artifacts=?,
                unresolved=?
            WHERE session_id=?
            """,
            (
                session10_record[1],
                session10_record[2],
                session10_record[3],
                session10_record[4],
                session10_record[5],
                session10_record[0],
            ),
        )
    print(DB_PATH)


if __name__ == "__main__":
    main()
