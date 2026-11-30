# Mathematical writing standard

State objects, hypotheses and conclusions precisely, using symbols where they
improve clarity. Introduce constructions when a mechanical question or proof
requires them. Explain motivation and interpretation in plain language.

## Blocks

Each block has one logical task. A structure's necessary components, an
equivalence, or an existence-and-uniqueness statement may belong together;
independent constructions or conclusions require separate blocks.

| Block | Content |
| --- | --- |
| Definition | Eligible data and one defined object or condition. Name it in italics within the content; bind arguments and quantify conditions. Use `:=` for objects and “if and only if” for conditions. |
| Notation | Symbols for previously defined objects; no new mathematical construction. |
| Theorem | A principal result, with explicit hypotheses and conclusion. |
| Proposition | A supporting result or specialized consequence. |
| Example | Supplied data and their short verification. Unnumbered. |
| Remark | Motivation, interpretation or scope. Unnumbered and untitled. |

Use Proposition rather than Corollary. Follow a result with its proof; keep
interpretation in a remark. Do not hide operative definitions or assumptions
inside remarks. An example's substantive derived results belong in separate
propositions or theorems.

State the types needed to read each block. A reference may identify an existing
model but must not hide the domains of new maps or replace hypotheses with
“as above” or “have the types in Definition …”.

Use `Recognizable name (variant): description` only when each part adds information.
Only outer title parentheses are bold. Keep adjacent block and proof spacing
consistent; number equations when a later reference needs them.

## Organization

Use “Correspondences” for sections containing several distinct comparisons.
Retain mathematical qualifiers such as “cotangent” and “ideal holonomic”.

Place boundary cases beside the results they clarify. The Applications section
assembles earlier constructions, from simple systems to composite ones.
Introduce each mechanical model as soon as its ingredients are available.
Separate its data, construction and derived results; reuse established
constructors and retain residual forces and domain restrictions. Give each
application family a subsection and avoid repeating every general theorem.

For the complete manuscript, begin contents, introduction, formal body,
conclusion, appendices and references on fresh pages. Other sections flow.
Keep headings with useful opening material and short statements with their
proofs. Short acknowledgements need no separate page; put the References
page break before its contents anchor.

## Notation

Reserve `q` for a configuration and `γ` for a configuration history.
Write tangent states `(q, v_q)` and time–state pairs `(t, (q, v_q))`.
Distinguish points, curves, tangent maps and coordinate differentials.
Retain product brackets when evaluating maps; specify pullbacks or composition
when domains differ. Bind symbols locally and keep their meaning within proofs.

Use `L` and `H` for scalar Lagrangians and Hamiltonians;
`\mathcal M_F`, `\mathcal M_L`, `\mathcal M_H`, `\mathcal M_C` for Newtonian,
Lagrangian, cotangent Hamiltonian and holonomic Newtonian models; and
`\mathscr E` for evolution models. Combine model indices in one subscript.
Retain `L_{\mathrm{tot}}` for angular momentum, `\mathcal P_Q` for cotangent
phase space and `\mathcal L_X` for Lie differentiation.
`ℓ_γ` denotes a configuration history's time–state lift.

## Models and correspondence

Keep these roles distinct and parallel across formulations:

| Role | Required content |
| --- | --- |
| Formulation | Eligible data, admissible histories and a fixed principle. |
| Principle | A named, typed law condition on those histories. |
| Mechanical model | Particular eligible data within that formulation. |
| Motion | An admissible history satisfying the principle for those data. |
| Field construction | Defining equation, regularity and uniqueness. |
| Realization | Exact correspondence through the prescribed history lift. |
| Associated evolution model | The model justified by the realization theorem. |

State the principle independently of the constructed field. Do not assert it
for every admissible history or add an independent motion family to the model.
Actual tuple lengths and hypotheses differ between formulations.
Singular Lagrangians remain eligible model data; regularity belongs to the
realization theorem. No generic formulation or motion-specification structure
is required in the paper; an internal Lean helper may support shared proofs.

Define evolution motion relative to its model. Before a model is available,
use integral curves to state local existence and uniqueness.
Use `Mot` for native and evolution motion families, with the model as subscript.

A realization uses the prescribed lift, not an arbitrary bijection of sets.
State both directions, inverse, interval and regularity. Distinguish validity
of the evolution model, uniqueness of its field for fixed domain and lift,
and uniqueness through initial data. Maximality transport must retain compared
domains; a local Legendre branch gives no maximality in a larger domain.

Distinguish field correspondence, motion correspondence and observable
preservation. Equal motions need not identify mass, force or observables.
Retain differences between C¹ and smooth, tangent and cotangent, regular and
hyperregular, open and full domains, and supplied and induced connections.
Use general state evolution whenever no configuration interpretation is needed.

## Sources and synchronization

Separate physical assumptions from consequences of definitions. Credit
established results and state comparison hypotheses. Lean checks encoded
statements; interpretation and manuscript correspondence require review.

Keep the paper map, coverage, Blueprint, documentation and numbering consistent.
Unnumbered examples and remarks must not inherit a preceding theorem's number.
