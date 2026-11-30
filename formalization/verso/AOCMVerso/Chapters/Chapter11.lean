import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "11. Ideal Holonomic Mechanics and Correspondences" =>
%%%
tag := "chapter-11"
file := "chapter-11"
htmlSplit := .never
number := false
%%%

# Constraints and virtual work
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "11.1" "Holonomic constraint (time-independent)" "paper-11-1"
Let $`M,Q` be configuration manifolds. A smooth embedding
$`i:Q\hookrightarrow M` is called a _time-independent holonomic
constraint_.

:::aocm_links
[Paper, p. 74](/../output/pdf/aocm.pdf#page=74) · {bpref "lean:AOCM.HolonomicConstraint"}[`HolonomicConstraint`]
:::
::::

::::aocm_block "Definition" "11.2" "Configuration degrees of freedom" "paper-11-2"
For a configuration manifold $`Q`, its number of
_configuration degrees of freedom_ is $`\dim Q`.

:::aocm_links
[Paper, p. 74](/../output/pdf/aocm.pdf#page=74) · {bpref "lean:AOCM.ConfigurationManifold"}[`ConfigurationManifold`]
:::
::::

::::aocm_block "Definition" "11.3" "Induced time–state map" "paper-11-3"
Let $`i:Q\hookrightarrow M` be a time-independent holonomic constraint.
Its _induced time–state map_ is


$$`\widehat i:\mathcal E_Q\to\mathcal E_M,\qquad
\widehat i\bigl((t,(q,v_q))\bigr)
 :=\bigl(t,(i(q),T_qi[v_q])\bigr).`



:::aocm_links
[Paper, p. 74](/../output/pdf/aocm.pdf#page=74) · {bpref "lean:AOCM.HolonomicConstraint.stateMap"}[`HolonomicConstraint.stateMap`]
:::
::::

::::aocm_block "Definition" "11.4" "Virtual displacement (holonomic)" "paper-11-4"
Let $`i:Q\hookrightarrow M` be a time-independent holonomic constraint
and $`q\in Q`. An element $`w_q\in T_qQ` is called an
_allowed virtual displacement at $`q`_; its ambient representative
is $`T_qi[w_q]\in T_{i(q)}M`.

:::aocm_links
[Paper, p. 74](/../output/pdf/aocm.pdf#page=74) · {bpref "lean:AOCM.HolonomicConstraint.VirtualDisplacement"}[`HolonomicConstraint.VirtualDisplacement`]
:::
::::

::::aocm_block "Definition" "11.5" "Virtual work" "paper-11-5"
Let $`i:Q\hookrightarrow M` be a time-independent holonomic constraint,
let $`q\in Q`, and let
$`\alpha\in T_{i(q)}^*M`. The _virtual work of $`\alpha`_ is the
linear functional


$$`\mathcal W_{i,q,\alpha}:T_qQ\to\mathbb R,\qquad
\mathcal W_{i,q,\alpha}(w_q):=\alpha[T_qi[w_q]].`



:::aocm_links
[Paper, p. 74](/../output/pdf/aocm.pdf#page=74) · {bpref "lean:AOCM.HolonomicConstraint.virtualWork"}[`HolonomicConstraint.virtualWork`]
:::
::::

::::aocm_block "Definition" "11.6" "Ideal constraint reaction" "paper-11-6"
Let $`i:Q\hookrightarrow M` be a time-independent holonomic constraint
and $`q\in Q`. The _ideal constraint reactions at $`q`_ form


$$`\mathcal R_{i,q}:=
\{\rho\in T_{i(q)}^*M:\forall w_q\in T_qQ,\ \rho[T_qi[w_q]]=0\}.`



:::aocm_links
[Paper, p. 75](/../output/pdf/aocm.pdf#page=75) · {bpref "lean:AOCM.HolonomicConstraint.IsIdealReaction"}[`HolonomicConstraint.IsIdealReaction`] · {bpref "lean:AOCM.HolonomicConstraint.reactionSpace"}[`HolonomicConstraint.reactionSpace`]
:::
::::

:::aocm_block "Remark" "" "" ""
A virtual displacement compares allowed configurations at a fixed time;
it is not an extra velocity or a prescribed actual motion.
:::

:::aocm_block "Remark" "" "" ""
Ideality is additional mechanical information: the allowed positions
alone do not imply that the reaction does no virtual work.
Holm, Schmah, and Stoica separate the constraint equations from the
normal-force assumption ([Holm et al. 2009](/references/#cite-holm2009geometric), Section 1.3, pp. 17–18).
The conormal formulation agrees with the dual holonomic d'Alembert
condition in ([Muñoz-Lecanda 2021](/references/#cite-munozlecanda2021), Section 3.1).
This formulation assumes a fixed constraint; moving constraints
require a separate treatment.
:::

# Holonomic Newtonian formulation
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "11.7" "Holonomic Newtonian principle: Newton's second law with an ideal reaction" "paper-11-7"
Let $`M,Q` be configuration manifolds, $`h` a mass metric on $`M`,
$`i:Q\hookrightarrow M` a smooth embedding, and
$`D\subseteq\mathcal E_Q` an evolution domain. Let
$`\widetilde F=(\widetilde F(z))_{z\in D}` be a covector family with


$$`\widetilde F(z)\in T_{i(\pi_D(z))}^*M\quad(z\in D),\qquad
\bigl[z\mapsto(i(\pi_D(z)),\widetilde F(z))\bigr]\in C^1(D,T^*M).`


Let $`I\subseteq\mathbb R` be a nonempty open interval and
$`\gamma\in\operatorname{Adm}_D(I)`, and put $`\beta:=i\circ\gamma`.
The history $`\gamma` satisfies the _holonomic Newtonian principle
for $`(h,i,\widetilde F)`_ if and only if there is a force history
$`\rho` along $`\beta` such that


$$`\forall t\in I,\qquad
\rho(t)\in\mathcal R_{i,\gamma(t)},\qquad
h_{\beta(t)}^\flat[A_{\nabla^h,\beta}(t)]
 =\widetilde F(\ell_\gamma(t))+\rho(t).`



:::aocm_links
[Paper, p. 75](/../output/pdf/aocm.pdf#page=75) · {bpref "lean:AOCM.HolonomicNewtonianPrinciple"}[`HolonomicNewtonianPrinciple`]
:::
::::

::::aocm_block "Definition" "11.8" "Holonomic Newtonian model" "paper-11-8"
A _holonomic Newtonian model_ is a tuple
$`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` with


$$`\begin{aligned}
&M,Q\text{ configuration manifolds},\\
&h\text{ a mass metric on }M,\\
&i:Q\hookrightarrow M\text{ a smooth embedding},\\
&D\subseteq\mathcal E_Q\text{ an evolution domain},\\
&\widetilde F(z)\in T_{i(\pi_D(z))}^*M\quad(z\in D),\\
&\bigl[z\mapsto(i(\pi_D(z)),\widetilde F(z))\bigr]
 \in C^1(D,T^*M).
\end{aligned}`


Its principle is the holonomic Newtonian principle.

:::aocm_links
[Paper, p. 75](/../output/pdf/aocm.pdf#page=75) · {bpref "lean:AOCM.HolonomicNewtonianModel"}[`HolonomicNewtonianModel`] · {bpref "lean:AOCM.HolonomicNewtonianModel.IsMotion"}[`HolonomicNewtonianModel.IsMotion`]
:::
::::

::::aocm_block "Definition" "11.9" "Holonomic Newtonian motion" "paper-11-9"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian model and
$`I\subseteq\mathbb R` a nonempty open interval.
The _holonomic Newtonian motions of $`\mathcal M_C` on $`I`_,
or _ideal constrained motions_, form


$$`\operatorname{Mot}_{\mathcal M_C}(I):=
\left\{\gamma\in\operatorname{Adm}_D(I):
\begin{array}{l}
\exists\text{ force history }\rho\text{ along }i\circ\gamma,\quad\forall t\in I,\\
\rho(t)\in\mathcal R_{i,\gamma(t)},\\
h_{i(\gamma(t))}^\flat[A_{\nabla^h,i\circ\gamma}(t)]
=\widetilde F(\ell_\gamma(t))+\rho(t)
\end{array}\right\}.`



:::aocm_links
[Paper, p. 75](/../output/pdf/aocm.pdf#page=75) · {bpref "lean:AOCM.HolonomicNewtonianModel.IsMotion"}[`HolonomicNewtonianModel.IsMotion`] · {bpref "lean:AOCM.HolonomicNewtonianModel.Motion"}[`HolonomicNewtonianModel.Motion`] · {bpref "lean:AOCM.HolonomicNewtonianModel.IsIdealMotion"}[`HolonomicNewtonianModel.IsIdealMotion`]
:::
::::

:::aocm_block "Remark" "" "" ""
The physical law combines the ambient Newton equation with
ideality of the reaction. The embedding specifies allowed
configurations, but does not imply this condition on forces.
The reaction is existential data in the native equation; its later
reconstruction and uniqueness are conclusions, not additional
laws.
:::

:::aocm_block "Notation" "" "Holonomic Newtonian realization" "not-holonomic-realization"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian model and
$`\mathscr E=(TQ,D,\Gamma)` an evolution model.
For every nonempty open interval $`I\subseteq\mathbb R`, put


$$`\ell_I:\operatorname{Mot}_{\mathcal M_C}(I)\to C^1(I,D),
\qquad\ell_I(\gamma):=\ell_\gamma.`


Write


$$`\mathscr E\mathrel{⤇} \mathcal M_C
\quad\Longleftrightarrow\quad
\mathscr E\mathrel{⤇}_{\ell}(\operatorname{Mot}_{\mathcal M_C}(I))_I,
\qquad\ell:=(\ell_I)_I.`


:::

# Reduction to intrinsic dynamics
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "11.10" "Induced force law" "paper-11-10"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian model.
Its _induced force law_ is the family
$`F_Q(z)\in T_q^*Q`, $`z=(t,(q,v_q))\in D`, defined by


$$`\forall w_q\in T_qQ,\qquad
F_Q(z)[w_q]:=\widetilde F(z)[T_qi[w_q]].`



:::aocm_links
[Paper, p. 76](/../output/pdf/aocm.pdf#page=76) · {bpref "lean:AOCM.HolonomicNewtonianModel.inducedForce"}[`HolonomicNewtonianModel.inducedForce`] · {bpref "lean:AOCM.HolonomicNewtonianModel.inducedForce_regular"}[`HolonomicNewtonianModel.inducedForce_regular`] · {bpref "lean:AOCM.HolonomicConstraint.exists_inducedMetric"}[`HolonomicConstraint.exists_inducedMetric`] · {bpref "lean:AOCM.HolonomicConstraint.differential_injective"}[`HolonomicConstraint.differential_injective`] · {bpref "lean:AOCM.HolonomicConstraint.pullbackForm_regular"}[`HolonomicConstraint.pullbackForm_regular`] · {bpref "lean:AOCM.HolonomicConstraint.inducedMetric_apply"}[`HolonomicConstraint.inducedMetric_apply`]
:::
::::

:::aocm_block "Notation" "" "Induced metric" "sec-embedded-prerequisites"
For a smooth embedding $`i:Q\hookrightarrow M` and a Riemannian
metric $`h` on $`M`, write


$$`(i^*h)_q(v_q,w_q):=h_{i(q)}(T_qi[v_q],T_qi[w_q])
\qquad(v_q,w_q\in T_qQ).`


:::

::::aocm_block "Definition" "11.11" "Induced Newtonian model" "paper-11-11"
For a holonomic Newtonian model
$`\mathcal M_C=(M,h,Q,i,D,\widetilde F)`, its
_induced Newtonian model_ is


$$`\mathcal M_{F,\mathcal M_C}:=(Q,D,i^*h,\nabla^{i^*h},F_Q).`



:::aocm_links
[Paper, p. 76](/../output/pdf/aocm.pdf#page=76) · {bpref "lean:AOCM.HolonomicNewtonianModel.toNewtonianModel"}[`HolonomicNewtonianModel.toNewtonianModel`]
:::
::::

:::aocm_proof
The induced metric $`i^*h` is smooth and positive definite because
$`i` is a smooth embedding. Its Levi–Civita connection exists and
is torsion-free ([Lee 2018](/references/#cite-lee2018riemannian), Chapter 5), so it is a
reference connection. The induced force $`F_Q` is $`C^1`:
its local components are products and sums of the $`C^1` components
of $`\widetilde F` and the smooth components of $`Ti`.
Thus $`F_Q\in\operatorname{Force}^1(D)`,
and the displayed tuple is a Newtonian model.
:::

::::aocm_block "Proposition" "11.12" "Induced Levi–Civita acceleration" "paper-11-12"
Let $`M,Q` be configuration manifolds, $`h` a mass metric on $`M`,
$`i:Q\hookrightarrow M` a smooth embedding, and $`g:=i^*h`.
For $`\gamma\in C^2(I,Q)`, put $`\beta:=i\circ\gamma`.
For every $`t\in I` and $`w\in T_{\gamma(t)}Q`,


$$`h_{\beta(t)}\bigl(A_{\nabla^h,\beta}(t),T_{\gamma(t)}i[w]\bigr)
 =g_{\gamma(t)}\bigl(A_{\nabla^g,\gamma}(t),w\bigr).`



:::aocm_links
[Paper, p. 77](/../output/pdf/aocm.pdf#page=77) · {bpref "lean:AOCM.HolonomicConstraint.induced_acceleration"}[`HolonomicConstraint.induced_acceleration`] · {bpref "lean:AOCM.Coordinates.residual_tangentLift"}[`Coordinates.residual_tangentLift`] · {bpref "lean:AOCM.MassMetric.natural_residual_tangent"}[`MassMetric.natural_residual_tangent`] · {bpref "lean:AOCM.MassMetric.kinetic_residual_tangent"}[`MassMetric.kinetic_residual_tangent`] · {bpref "lean:AOCM.HolonomicConstraint.kineticLagrangian_pullback"}[`HolonomicConstraint.kineticLagrangian_pullback`] · {bpref "lean:AOCM.HolonomicConstraint.induced_connector"}[`HolonomicConstraint.induced_connector`] · {bpref "lean:AOCM.HolonomicConstraint.mapHistory_velocity"}[`HolonomicConstraint.mapHistory_velocity`]
:::
::::

:::aocm_proof
Let $`P_q` be the $`h`-orthogonal projection of $`T_{i(q)}M`
onto $`T_qi(T_qQ)`. Projecting the ambient covariant derivative
and transporting it through $`T_qi` defines a connection on $`Q`.
It is metric compatible, since pairing with a tangent vector removes
the normal component of the ambient derivative. It is torsion free: for ambient extensions $`\widetilde X,\widetilde Y`
of the pushed-forward fields,
$`[\widetilde X,\widetilde Y](i(q))=T_qi[[X,Y](q)]`.
Uniqueness of the Levi–Civita connection identifies it with $`\nabla^g`.
Applying this identity along $`\gamma` yields


$$`P_{\gamma(t)}[A_{\nabla^h,\beta}(t)]
 =T_{\gamma(t)}i[A_{\nabla^g,\gamma}(t)].`


Pair with $`T_{\gamma(t)}i[w]` and use the definition of $`g`.
:::

::::aocm_block "Theorem" "11.13" "D'Alembert–Lagrange principle (holonomic): ambient–intrinsic correspondence" "paper-11-13"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian model. Put $`g:=i^*h`, and let
$`\gamma\in\operatorname{Adm}_D(I)`, with $`\beta=i\circ\gamma`.
The following conditions are equivalent:


$$`\begin{array}{ll}
\textup{(i)}&\gamma\text{ is an ideal constrained motion of }\mathcal M_C;\\[2pt]
\textup{(ii)}&
\bigl(h_{\beta(t)}^\flat[A_{\nabla^h,\beta}(t)]
 -\widetilde F(\ell_\gamma(t))\bigr)[T_{\gamma(t)}i[w]]=0\\
&\qquad(t\in I,\ w\in T_{\gamma(t)}Q);\\[2pt]
\textup{(iii)}&g_{\gamma(t)}^\flat[A_{\nabla^g,\gamma}(t)]
 =F_Q(\ell_\gamma(t))\quad(t\in I).
\end{array}`



:::aocm_links
[Paper, p. 77](/../output/pdf/aocm.pdf#page=77) · {bpref "lean:AOCM.HolonomicNewtonianModel.ideal_iff_intrinsic"}[`HolonomicNewtonianModel.ideal_iff_intrinsic`]
:::
::::

:::aocm_proof
The ambient equation forces
$`\rho(t)=h_{\beta(t)}^\flat[A_{\nabla^h,\beta}(t)]
-\widetilde F(\ell_\gamma(t))`.
This family is continuous, and its ideality is precisely (ii).
Hence (i)$`\Longleftrightarrow`(ii).
By Proposition [11.12](/chapter-11/#paper-11-12), evaluating the residual
in (ii) on $`T_{\gamma(t)}i[w]` gives


$$`\bigl(g_{\gamma(t)}^\flat[A_{\nabla^g,\gamma}(t)]
       -F_Q(\ell_\gamma(t))\bigr)[w].`


Its vanishing for every $`w` is equality of the two covectors in (iii).
:::

::::aocm_block "Proposition" "11.14" "Ideal reaction along a holonomic motion" "paper-11-14"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian
model, $`\gamma\in\operatorname{Mot}_{\mathcal M_C}(I)`, and
$`\beta:=i\circ\gamma`. Its unique ideal reaction is


$$`\rho(t)=h_{\beta(t)}^\flat[A_{\nabla^h,\beta}(t)]
 -\widetilde F(\ell_\gamma(t))\qquad(t\in I).`



:::aocm_links
[Paper, p. 77](/../output/pdf/aocm.pdf#page=77) · {bpref "lean:AOCM.HolonomicNewtonianModel.reaction_unique"}[`HolonomicNewtonianModel.reaction_unique`]
:::
::::

:::aocm_proof
Rearrange the ambient equation in the holonomic Newtonian principle.
Theorem [11.13](/chapter-11/#paper-11-13) verifies ideality.
:::

:::aocm_block "Remark" "" "" ""
The intrinsic equation removes the unknown reaction from the equation
that determines motion; the ambient equation recovers it afterwards.
Mu\ noz-Lecanda gives this projection and reconstruction in
([Muñoz-Lecanda 2021](/references/#cite-munozlecanda2021), Section 3.1), and also treats time- and
velocity-dependent applied forces ([Muñoz-Lecanda 2021](/references/#cite-munozlecanda2021), Section 5).
This conclusion uses ideal reactions and the induced metric; an
arbitrary independent reference connection need not satisfy the
projection identity.
:::

::::aocm_block "Theorem" "11.15" "Holonomic Newtonian realization" "paper-11-15"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian model.
The field $`\Gamma_{i^*h,\nabla^{i^*h},F_Q}` is the unique evolution field
$`\Gamma` on $`D` satisfying


$$`\mathscr E=(TQ,D,\Gamma)\text{ is an evolution model},
\qquad\mathscr E\mathrel{⤇}\mathcal M_C.`



:::aocm_links
[Paper, p. 78](/../output/pdf/aocm.pdf#page=78) · {bpref "lean:AOCM.HolonomicNewtonianModel.toEvolutionModel_motion_iff"}[`HolonomicNewtonianModel.toEvolutionModel_motion_iff`] · {bpref "lean:AOCM.HolonomicNewtonianModel.realizes"}[`HolonomicNewtonianModel.realizes`] · {bpref "lean:AOCM.HolonomicNewtonianModel.realizesModel"}[`HolonomicNewtonianModel.realizesModel`] · {bpref "lean:AOCM.HolonomicNewtonianModel.realization_unique"}[`HolonomicNewtonianModel.realization_unique`] · {bpref "lean:AOCM.HolonomicNewtonianModel.existsUnique_realization"}[`HolonomicNewtonianModel.existsUnique_realization`]
:::
::::

:::aocm_proof
Theorem [4.16](/chapter-4/#paper-4-16) supplies the evolution realization
of the induced Newtonian model $`\mathcal M_{F,\mathcal M_C}`.
Theorem [11.13](/chapter-11/#paper-11-13) gives
$`\operatorname{Mot}_{\mathcal M_C}(I)
=\operatorname{Mot}_{\mathcal M_{F,\mathcal M_C}}(I)`
for every nonempty open interval $`I`. Thus the same field realizes
$`\mathcal M_C`. Proposition [2.21](/chapter-2/#paper-2-21) gives uniqueness.
:::

::::aocm_block "Definition" "11.16" "Associated evolution model (holonomic Newtonian)" "paper-11-16"
Let $`\mathcal M_C` be a holonomic Newtonian model with data
$`(M,h,Q,i,D,\widetilde F)`.
Its _associated evolution model_ is the unique realization from
Theorem [11.15](/chapter-11/#paper-11-15):


$$`\mathscr E_{\mathcal M_C}:=(TQ,D,\Gamma_{i^*h,\nabla^{i^*h},F_Q}).`



:::aocm_links
[Paper, p. 78](/../output/pdf/aocm.pdf#page=78) · {bpref "lean:AOCM.HolonomicNewtonianModel.toEvolutionModel"}[`HolonomicNewtonianModel.toEvolutionModel`] · {bpref "lean:AOCM.HolonomicNewtonianModel.toEvolutionModel_isSecondOrder"}[`HolonomicNewtonianModel.toEvolutionModel_isSecondOrder`] · {bpref "lean:AOCM.HolonomicNewtonianModel.toEvolutionModel_field"}[`HolonomicNewtonianModel.toEvolutionModel_field`]
:::
::::

::::aocm_block "Proposition" "11.17" "Holonomic Newtonian–evolution motion correspondence" "paper-11-17"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian model.
For every nonempty open interval $`I\subseteq\mathbb R`,


$$`\operatorname{Mot}_{\mathcal M_C}(I)
\xrightarrow{\ \sim\ }\operatorname{Mot}_{\mathscr E_{\mathcal M_C}}(I),
\qquad \gamma\longmapsto\ell_\gamma,`


with inverse $`\eta\mapsto\pi_D\circ\eta`.

:::aocm_links
[Paper, p. 78](/../output/pdf/aocm.pdf#page=78) · {bpref "lean:AOCM.HolonomicNewtonianModel.motionEquiv_bijective"}[`HolonomicNewtonianModel.motionEquiv_bijective`] · {bpref "lean:AOCM.HolonomicNewtonianModel.motionEquiv_curve"}[`HolonomicNewtonianModel.motionEquiv_curve`]
:::
::::

:::aocm_proof
Theorem [11.15](/chapter-11/#paper-11-15) and
Proposition [2.18](/chapter-2/#paper-2-18) give the bijection.
Projection recovers the original history, giving the stated inverse.
:::

::::aocm_block "Proposition" "11.18" "Maximality under holonomic Newtonian realization" "paper-11-18"
Let $`\mathcal M_C` be a holonomic Newtonian model,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\gamma\in\operatorname{Mot}_{\mathcal M_C}(I)`.
The lift $`\ell_\gamma` is maximal for $`\mathscr E_{\mathcal M_C}`
if and only if


$$`\begin{gathered}
\forall J\supseteq I\text{ nonempty open interval},\quad
\forall\widetilde\gamma\in\operatorname{Mot}_{\mathcal M_C}(J),\\
\widetilde\gamma|_I=\gamma\quad\Longrightarrow\quad J=I.
\end{gathered}`



:::aocm_links
[Paper, p. 78](/../output/pdf/aocm.pdf#page=78) · {bpref "lean:AOCM.HolonomicNewtonianModel.motionEquiv_isMaximal_iff"}[`HolonomicNewtonianModel.motionEquiv_isMaximal_iff`] · {bpref "lean:AOCM.HolonomicNewtonianModel.motionEquiv_extends_iff"}[`HolonomicNewtonianModel.motionEquiv_extends_iff`] · {bpref "lean:AOCM.HolonomicNewtonianModel.motionEquiv_restrict"}[`HolonomicNewtonianModel.motionEquiv_restrict`]
:::
::::

:::aocm_proof
The lift and inverse of Proposition [11.17](/chapter-11/#paper-11-17)
commute with restriction. They therefore send proper extensions to
proper extensions in both directions.
:::

::::aocm_block "Theorem" "11.19" "Local determinism (ideal holonomic constraints): unique maximal motion" "paper-11-19"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian model
and $`z_0=(t_0,(q_0,v_{q_0}))\in D`.
There is a unique pair $`(I,\gamma)`, where $`I\subseteq\mathbb R` is a nonempty
open interval containing $`t_0` and
$`\gamma\in\operatorname{Mot}_{\mathcal M_C}(I)` satisfies $`\ell_\gamma(t_0)=z_0`,
with the following property: every nonempty open interval $`J` containing
$`t_0` and every $`\widetilde\gamma\in\operatorname{Mot}_{\mathcal M_C}(J)`
with $`\ell_{\widetilde\gamma}(t_0)=z_0` satisfy


$$`J\subseteq I,\qquad \widetilde\gamma=\gamma|_J.`



:::aocm_links
[Paper, p. 78](/../output/pdf/aocm.pdf#page=78) · {bpref "lean:AOCM.HolonomicNewtonianModel.maximal_ideal_extending_all"}[`HolonomicNewtonianModel.maximal_ideal_extending_all`] · {bpref "lean:AOCM.HolonomicNewtonianModel.unique_maximal_ideal_motion"}[`HolonomicNewtonianModel.unique_maximal_ideal_motion`]
:::
::::

:::aocm_proof
Apply Theorem [3.3](/chapter-3/#paper-3-3) to $`\mathscr E_{\mathcal M_C}` and use
Proposition [11.17](/chapter-11/#paper-11-17). The time–state lift and
its inverse commute with restriction to subintervals, so they transfer
the maximal motion and its universal extension property.
:::

::::aocm_block "Theorem" "11.20" "Holonomic reduction (natural Lagrangian)" "paper-11-20"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic Newtonian model and
$`V\in C^\infty(\mathbb R\times M,\mathbb R)`. Suppose
$`\widetilde F((t,(q,v_q)))=-d_MV((t,i(q)))` on $`D`.
Put $`g:=i^*h`, define $`U((t,q)):=V((t,i(q)))`, and define the
Lagrangian on $`D` by


$$`L_Q\bigl((t,(q,v_q))\bigr)
 :=\tfrac12 g_q(v_q,v_q)-U((t,q)).`


Let $`\mathcal M_{L,Q}:=(Q,D,L_Q)` be the resulting Lagrangian model.
For every nonempty open interval $`I\subseteq\mathbb R`,


$$`\operatorname{Mot}_{\mathcal M_C}(I)
 =\operatorname{Mot}_{\mathcal M_{L,Q}}(I).`



:::aocm_links
[Paper, p. 79](/../output/pdf/aocm.pdf#page=79) · {bpref "lean:AOCM.HolonomicNewtonianModel.natural_reduction"}[`HolonomicNewtonianModel.natural_reduction`] · {bpref "lean:AOCM.HolonomicNewtonianModel.pullPotential_differential"}[`HolonomicNewtonianModel.pullPotential_differential`]
:::
::::

:::aocm_proof
The chain rule gives $`F_Q((t,(q,v_q)))=-d_QU((t,q))`.
For every $`\gamma\in\operatorname{Adm}_D(I)`,
Theorems [11.13](/chapter-11/#paper-11-13) and [9.20](/chapter-9/#paper-9-20)
identify the holonomic Newtonian principle with the Lagrangian
principle for $`L_Q`. Thus the two motion families are equal.
:::

:::aocm_block "Remark" "" "" ""
This is a conditional equivalence between eliminating ideal reactions
and restricting the natural Lagrangian to $`TQ`; compare
([Marsden and Ratiu 1999](/references/#cite-marsden1999introduction), Theorem 8.3.3 and Section 8.4).
It does not identify arbitrary velocity constraints with configuration
submanifolds, or equate nonholonomic and constrained-action procedures.
:::

# Constraint equations and multipliers
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "11.21" "Holonomic degrees of freedom: regular constraint count" "paper-11-21"
Let $`M` be a configuration manifold, $`1\leq k\leq\dim M`,
$`f\in C^\infty(M,\mathbb R^k)`, and $`Q:=f^{-1}(\{0\})\ne\varnothing`.
Suppose $`\operatorname{rank}df_x=k` for every $`x\in Q`, and let
$`i:Q\hookrightarrow M` be the inclusion.
Then $`Q` is an embedded configuration manifold of dimension


$$`\dim Q=\dim M-k.`



:::aocm_links
[Paper, p. 79](/../output/pdf/aocm.pdf#page=79) · {bpref "lean:AOCM.regular_constraint_manifold"}[`regular_constraint_manifold`] · {bpref "lean:AOCM.exists_regular_level_embedding"}[`exists_regular_level_embedding`] · {bpref "lean:AOCM.exists_levelNormalChart"}[`exists_levelNormalChart`] · {bpref "lean:AOCM.level_inclusion_embedding"}[`level_inclusion_embedding`]
:::
::::

:::aocm_proof
Apply the regular level-set theorem
([Lee 2013](/references/#cite-lee2013smooth), Chapter 5).
:::

::::aocm_block "Proposition" "11.22" "Tangent spaces of a regular constraint" "paper-11-22"
Let $`M` be a configuration manifold, $`1\leq k\leq\dim M`,
$`f\in C^\infty(M,\mathbb R^k)`, and $`Q:=f^{-1}(\{0\})\ne\varnothing`.
Suppose $`\operatorname{rank}df_x=k` for every $`x\in Q`, and let
$`i:Q\hookrightarrow M` be the inclusion.
Then


$$`T_qi(T_qQ)=\ker df_{i(q)}\qquad(q\in Q).`



:::aocm_links
[Paper, p. 79](/../output/pdf/aocm.pdf#page=79) · {bpref "lean:AOCM.ConstraintEquations.tangent_eq_kernel"}[`ConstraintEquations.tangent_eq_kernel`]
:::
::::

:::aocm_proof
In a regular level-set chart, $`f` is a coordinate projection and
$`Q` is its zero level. The differential kernel is exactly the
coordinate tangent space of that level.
:::

::::aocm_block "Proposition" "11.23" "Dimension of constrained position–velocity data" "paper-11-23"
Let $`M` be a configuration manifold, $`1\leq k\leq\dim M`,
$`f\in C^\infty(M,\mathbb R^k)`, and $`Q:=f^{-1}(\{0\})\ne\varnothing`.
Suppose $`\operatorname{rank}df_x=k` for every $`x\in Q`, and let
$`i:Q\hookrightarrow M` be the inclusion.
Every nonempty open subset $`O\subseteq TQ` satisfies


$$`\dim O=2(\dim M-k).`



:::aocm_links
[Paper, p. 79](/../output/pdf/aocm.pdf#page=79) · {bpref "lean:AOCM.ConstraintEquations.dimension_and_tangent"}[`ConstraintEquations.dimension_and_tangent`]
:::
::::

:::aocm_proof
Proposition [11.21](/chapter-11/#paper-11-21) gives $`\dim Q=\dim M-k`.
Tangent-bundle charts give $`\dim TQ=2\dim Q`, and an open subset
has the dimension of its ambient manifold.
:::

:::aocm_block "Remark" "" "" ""
The regular holonomic count subtracts the number of independent
constraints, not the number of equations written down
([Tong ](/references/#cite-tongdynamics), Section 2.3.1). It counts configurations and their
position–velocity initial data; gauge identifications, singular
constraints, and nonholonomic restrictions require further analysis.
:::

:::aocm_block "Remark" "" "" ""
Every embedded submanifold has a regular level-set description locally.
Definition [11.1](/chapter-11/#paper-11-1) does not require one global
regular defining map.
:::

::::aocm_block "Proposition" "11.24" "Lagrange multipliers: representation of ideal reactions" "paper-11-24"
Let $`M` be a configuration manifold, $`1\leq k\leq\dim M`,
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`,
$`Q:=f^{-1}(\{0\})\ne\varnothing`, and $`i:Q\hookrightarrow M`
the inclusion. Suppose $`\operatorname{rank}df_x=k` for every $`x\in Q`.
For every $`q\in Q` and $`\rho\in T_{i(q)}^*M`,


$$`\rho\in\mathcal R_{i,q}
\quad\Longleftrightarrow\quad
\exists!\,\lambda=(\lambda_1,\ldots,\lambda_k)\in\mathbb R^k,
\qquad \rho=\sum_{\alpha=1}^k\lambda_\alpha\,df^\alpha_{i(q)}.`



:::aocm_links
[Paper, p. 80](/../output/pdf/aocm.pdf#page=80) · {bpref "lean:AOCM.ConstraintEquations.ideal_iff_multipliers"}[`ConstraintEquations.ideal_iff_multipliers`]
:::
::::

:::aocm_proof
By Proposition [11.22](/chapter-11/#paper-11-22), allowed tangent
vectors form $`\ker df_{i(q)}`. The covectors $`df^\alpha_{i(q)}`
are independent and annihilate this kernel. Their span has dimension $`k`, equal to the
annihilator dimension of that kernel. They therefore form a basis
of $`\mathcal R_{i,q}`, proving existence and uniqueness of coefficients.
:::

::::aocm_block "Definition" "11.25" "Constraint Gram matrix" "paper-11-25"
Let $`M` be a configuration manifold, $`1\leq k\leq\dim M`,
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`,
$`Q:=f^{-1}(\{0\})\ne\varnothing`, and $`i:Q\hookrightarrow M`
the inclusion. Suppose $`\operatorname{rank}df_x=k` for every $`x\in Q`.
Let $`h` be a mass metric on $`M`. The _constraint Gram matrix_
is the function


$$`G:Q\to\mathbb R^{k\times k},\qquad
G_{\alpha\beta}(q):=
 df^\alpha_{i(q)}[h_{i(q)}^\sharp(df^\beta_{i(q)})].`



:::aocm_links
[Paper, p. 80](/../output/pdf/aocm.pdf#page=80) · {bpref "lean:AOCM.ConstraintEquations.gram"}[`ConstraintEquations.gram`]
:::
::::

::::aocm_block "Proposition" "11.26" "Positive definiteness of the constraint Gram matrix" "paper-11-26"
Let $`M` be a configuration manifold, $`1\leq k\leq\dim M`,
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`,
$`Q:=f^{-1}(\{0\})\ne\varnothing`, and $`i:Q\hookrightarrow M`
the inclusion. Suppose $`\operatorname{rank}df_x=k` for every $`x\in Q`.
Let $`h` be a mass metric on $`M`. Then the constraint Gram matrix
satisfies


$$`\forall q\in Q,\ \forall c\in\mathbb R^k\setminus\{0\},\qquad
c^{\mathsf T}G(q)c>0.`



:::aocm_links
[Paper, p. 80](/../output/pdf/aocm.pdf#page=80) · {bpref "lean:AOCM.ConstraintEquations.gram_positive"}[`ConstraintEquations.gram_positive`]
:::
::::

:::aocm_proof
Since $`\nu:=\sum_\alpha c_\alpha df^\alpha_{i(q)}\ne0`,
$`c^{\mathsf T}G(q)c=h_{i(q)}(h_{i(q)}^\sharp\nu,h_{i(q)}^\sharp\nu)>0`.
:::

:::aocm_block "Notation" "" "Riemannian Hessian" "not-riemannian-hessian"
For a smooth manifold $`M`, a smooth function $`f:M\to\mathbb R`,
a Riemannian metric $`h` on $`M`, $`x\in M`, and
$`u,w\in T_xM`, write


$$`\operatorname{Hess}_h f|_x(u,w)
 :=X(Yf)(x)-df_x[(\nabla^h_XY)(x)],
\qquad X(x)=u,\quad Y(x)=w.`


This is independent of the smooth local extensions $`X,Y`; its
coordinate components are
$`\partial_i\partial_jf-\sum_a C^a_{ij}\partial_af`
([Lee 2018](/references/#cite-lee2018riemannian), Chapter 5).
:::

::::aocm_block "Definition" "11.27" "Constraint acceleration residual" "paper-11-27"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic
Newtonian model, $`1\leq k\leq\dim M`, and
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`, with
$`Q=f^{-1}(\{0\})`, $`i` the inclusion, and
$`\operatorname{rank}df_x=k` for every $`x\in Q`.
The _constraint acceleration residual_ is the map
$`b:D\to\mathbb R^k` with components


$$`b_\alpha((t,(q,v_q))):=
\operatorname{Hess}_h f^\alpha|_{i(q)}(T_qi[v_q],T_qi[v_q])
+df^\alpha_{i(q)}[h_{i(q)}^\sharp(\widetilde F((t,(q,v_q))))].`



:::aocm_links
[Paper, p. 81](/../output/pdf/aocm.pdf#page=81) · {bpref "lean:AOCM.HolonomicNewtonianModel.multiplierRHS"}[`HolonomicNewtonianModel.multiplierRHS`]
:::
::::

::::aocm_block "Definition" "11.28" "Constraint multiplier field" "paper-11-28"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic
Newtonian model, $`1\leq k\leq\dim M`, and
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`, with
$`Q=f^{-1}(\{0\})`, $`i` the inclusion, and
$`\operatorname{rank}df_x=k` for every $`x\in Q`.
The _constraint multiplier field_ is


$$`\lambda:D\to\mathbb R^k,\qquad
\lambda(z):=-G(\pi_D(z))^{-1}b(z),`


where $`G` is the constraint Gram matrix and $`b` the constraint
acceleration residual.

:::aocm_links
[Paper, p. 81](/../output/pdf/aocm.pdf#page=81) · {bpref "lean:AOCM.HolonomicNewtonianModel.multipliers"}[`HolonomicNewtonianModel.multipliers`]
:::
::::

:::aocm_proof
Proposition [11.26](/chapter-11/#paper-11-26) makes $`G(\pi_D(z))` invertible.
:::

::::aocm_block "Definition" "11.29" "Reconstructed constraint reaction field" "paper-11-29"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic
Newtonian model, $`1\leq k\leq\dim M`, and
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`, with
$`Q=f^{-1}(\{0\})`, $`i` the inclusion, and
$`\operatorname{rank}df_x=k` for every $`x\in Q`.
The _reconstructed constraint reaction field_ is the covector family


$$`R(z):=\sum_{\alpha=1}^k\lambda_\alpha(z)\,df^\alpha_{i(q)}
\in T_{i(q)}^*M,
\qquad z=(t,(q,v_q))\in D,`


where $`\lambda:D\to\mathbb R^k` is the constraint multiplier field.

:::aocm_links
[Paper, p. 81](/../output/pdf/aocm.pdf#page=81) · {bpref "lean:AOCM.HolonomicNewtonianModel.reactionState"}[`HolonomicNewtonianModel.reactionState`]
:::
::::

::::aocm_block "Proposition" "11.30" "Regularity of the constraint reaction field" "paper-11-30"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic
Newtonian model, $`1\leq k\leq\dim M`, and
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`, with
$`Q=f^{-1}(\{0\})`, $`i` the inclusion, and
$`\operatorname{rank}df_x=k` for every $`x\in Q`.
Then the reconstructed reaction field satisfies


$$`\bigl[z\mapsto(i(\pi_D(z)),R(z))\bigr]\in C^1(D,T^*M).`



:::aocm_links
[Paper, p. 81](/../output/pdf/aocm.pdf#page=81) · {bpref "lean:AOCM.HolonomicNewtonianModel.reactionState_regular"}[`HolonomicNewtonianModel.reactionState_regular`]
:::
::::

:::aocm_proof
The matrix $`G` and its inverse are smooth. The residual $`b` is $`C^1`
because $`\widetilde F` is $`C^1`; hence $`\lambda=-G^{-1}b` is $`C^1`.
The smooth covectors $`df^\alpha` then give the claimed regularity.
:::

::::aocm_block "Theorem" "11.31" "Lagrange multipliers (holonomic): reaction reconstruction" "paper-11-31"
Let $`\mathcal M_C=(M,h,Q,i,D,\widetilde F)` be a holonomic
Newtonian model, $`1\leq k\leq\dim M`, and
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`, with
$`Q=f^{-1}(\{0\})`, $`i` the inclusion, and
$`\operatorname{rank}df_x=k` for every $`x\in Q`.
Let $`I\subseteq\mathbb R` be a nonempty open interval,
$`\gamma\in\operatorname{Adm}_D(I)`, and $`\beta:=i\circ\gamma`.
For the reconstructed constraint reaction field $`R`,


$$`\gamma\in\operatorname{Mot}_{\mathcal M_C}(I)
\quad\Longleftrightarrow\quad
\forall t\in I,\quad
h_{\beta(t)}^\flat[A_{\nabla^h,\beta}(t)]
=\widetilde F(\ell_\gamma(t))+R(\ell_\gamma(t)).`



:::aocm_links
[Paper, p. 82](/../output/pdf/aocm.pdf#page=82) · {bpref "lean:AOCM.HolonomicNewtonianModel.multiplier_reconstruction"}[`HolonomicNewtonianModel.multiplier_reconstruction`] · {bpref "lean:AOCM.HolonomicNewtonianModel.constraint_acceleration"}[`HolonomicNewtonianModel.constraint_acceleration`] · {bpref "lean:AOCM.HolonomicNewtonianModel.reactionState_ideal"}[`HolonomicNewtonianModel.reactionState_ideal`] · {bpref "lean:AOCM.HolonomicNewtonianModel.reactionValue_eq_state_of_ideal"}[`HolonomicNewtonianModel.reactionValue_eq_state_of_ideal`]
:::
::::

:::aocm_proof
Twice differentiating $`f^\alpha\circ\beta=0` gives


$$`0=\operatorname{Hess}_h f^\alpha|_{\beta(t)}(\dot\beta(t),\dot\beta(t))
+df^\alpha_{\beta(t)}[A_{\nabla^h,\beta}(t)].`


For an ideal motion, Proposition [11.24](/chapter-11/#paper-11-24)
writes the reaction uniquely as
$`\rho(t)=\sum_\alpha\kappa_\alpha(t)df^\alpha_{\beta(t)}`.
Substitution of the ambient equation yields
$`G(\gamma(t))\kappa(t)=-b(\ell_\gamma(t))`, so
$`\kappa=\lambda\circ\ell_\gamma` and $`\rho=R\circ\ell_\gamma`.
Conversely, $`R(z)` annihilates allowed displacements. Its restriction
along $`\gamma` is continuous by Proposition [11.30](/chapter-11/#paper-11-30),
so the displayed equation supplies an ideal force history.
:::

:::aocm_block "Remark" "" "" ""
The multiplier values depend on the defining functions; the reaction
covector does not.
:::

:::aocm_block "Remark" "" "" ""
The position equation $`f\circ\beta=0`, its tangent velocity
condition, and the ambient Newton equation form constrained
differential-algebraic equations
([Tong ](/references/#cite-tongdynamics), Section 2.3.1). The reconstruction formula resolves
the multipliers on the admissible state manifold without adding them
as independent initial data. It does not address arbitrary singular
differential-algebraic systems.
:::

::::aocm_block "Example" "" "Particle on a sphere: nonzero ideal reaction" "paper-11-ex1"
Let $`M=\mathbb R^d`, $`d\geq2`, $`m,r>0`,
$`h=m\langle\cdot,\cdot\rangle`, and
$`f(x)=\tfrac12(\|x\|^2-r^2)`. Use Cartesian tangent components,
$`Q=f^{-1}(\{0\})` with inclusion $`i`,
$`D=\mathcal E_Q`, and $`\widetilde F=0`.
For $`z=(t,(q,v_q))\in D`, write $`x=i(q)` and
$`u=T_qi[v_q]` in Cartesian components; then $`u\perp x`, and


$$`R(z)[w]=-\frac{m\|u\|^2}{r^2}\langle x,w\rangle
\qquad(w\in\mathbb R^d).`


Indeed, $`G_{11}(q)=r^2/m` and $`b_1(z)=\|u\|^2` in the reconstruction formula.
For every nonzero $`u`, the displayed covector is nonzero and annihilates
$`T_qi(T_qQ)=x^\perp`. Thus an ideal reaction need not vanish.

:::aocm_links
[Paper, p. 82](/../output/pdf/aocm.pdf#page=82) · {bpref "lean:AOCM.HolonomicExamples.sphere_reaction"}[`HolonomicExamples.sphere_reaction`] · {bpref "lean:AOCM.Cartesian.scalarMassMetric_acceleration"}[`Cartesian.scalarMassMetric_acceleration`] · {bpref "lean:AOCM.SphericalConstraint.exists_constraint"}[`SphericalConstraint.exists_constraint`] · {bpref "lean:AOCM.SphericalConstraint.scalar_hessian"}[`SphericalConstraint.scalar_hessian`] · {bpref "lean:AOCM.SphericalConstraint.unforced_ideal_iff_ambient"}[`SphericalConstraint.unforced_ideal_iff_ambient`] · {bpref "lean:AOCM.HolonomicExamples.unforced_ideal_iff_free"}[`HolonomicExamples.unforced_ideal_iff_free`]
:::
::::

# Equilibrium and second variation
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "11.32" "Constrained equilibrium" "paper-11-32"
Let $`\mathcal M_C=(M,h,Q,i,\mathcal E_Q,\widetilde F)` be a holonomic
Newtonian model with $`\widetilde F` independent of time.
A configuration $`q_0\in Q` is a _constrained equilibrium_ if and only if


$$`[t\mapsto q_0]\in\operatorname{Mot}_{\mathcal M_C}(\mathbb R).`



:::aocm_links
[Paper, p. 82](/../output/pdf/aocm.pdf#page=82) · {bpref "lean:AOCM.HolonomicNewtonianModel.IsEquilibrium"}[`HolonomicNewtonianModel.IsEquilibrium`]
:::
::::

::::aocm_block "Theorem" "11.33" "Principle of virtual work (equilibrium)" "paper-11-33"
Let $`\mathcal M_C=(M,h,Q,i,\mathcal E_Q,\widetilde F)` be a holonomic
Newtonian model with $`\widetilde F` independent of time, and let $`q_0\in Q`.
Then $`q_0` is a constrained equilibrium if and only if


$$`\forall w\in T_{q_0}Q,\qquad
\widetilde F\bigl((0,(q_0,0_{q_0}))\bigr)[T_{q_0}i[w]]=0.`


Here $`0_{q_0}` is the zero tangent vector at $`q_0`.

:::aocm_links
[Paper, p. 83](/../output/pdf/aocm.pdf#page=83) · {bpref "lean:AOCM.HolonomicNewtonianModel.equilibrium_iff_virtualWork"}[`HolonomicNewtonianModel.equilibrium_iff_virtualWork`] · {bpref "lean:AOCM.HolonomicNewtonianModel.constant_ideal_iff"}[`HolonomicNewtonianModel.constant_ideal_iff`] · {bpref "lean:AOCM.HolonomicNewtonianModel.constant_appliedAlong"}[`HolonomicNewtonianModel.constant_appliedAlong`] · {bpref "lean:AOCM.ReferenceConnection.acceleration_eq_zero_of_constant"}[`ReferenceConnection.acceleration_eq_zero_of_constant`]
:::
::::

:::aocm_proof
A constant history has zero velocity and covariant acceleration.
Theorem [11.13](/chapter-11/#paper-11-13) therefore reduces its
motion condition to $`F_Q((t,(q_0,0_{q_0})))=0`.
Time independence makes evaluation at $`t=0` sufficient.
:::

:::aocm_block "Remark" "" "" ""
Equilibrium requires zero virtual work of the applied force, not zero
ambient applied force. A reaction may balance a nonzero applied force.
:::

::::aocm_block "Proposition" "11.34" "Constrained potential energy: equilibrium criterion" "paper-11-34"
Let


$$`\mathcal M_C=(M,h,Q,i,\mathcal E_Q,\widetilde F)`


be a holonomic Newtonian model and $`V\in C^\infty(M,\mathbb R)`, with
$`\widetilde F((t,(q,v_q)))=-dV_{i(q)}`.
Put $`U:=V\circ i`. Then, for every $`q_0\in Q`,


$$`q_0\text{ is a constrained equilibrium}
\quad\Longleftrightarrow\quad dU_{q_0}=0.`



:::aocm_links
[Paper, p. 83](/../output/pdf/aocm.pdf#page=83) · {bpref "lean:AOCM.HolonomicNewtonianModel.equilibrium_iff_critical"}[`HolonomicNewtonianModel.equilibrium_iff_critical`] · {bpref "lean:AOCM.HolonomicNewtonianModel.pullScalar_differential"}[`HolonomicNewtonianModel.pullScalar_differential`]
:::
::::

:::aocm_proof
The chain rule gives $`F_Q((t,(q,v_q)))=-dU_q`.
Apply Theorem [11.33](/chapter-11/#paper-11-33).
:::

::::aocm_block "Proposition" "11.35" "Constrained potential energy: equilibrium multipliers" "paper-11-35"
Let


$$`\mathcal M_C=(M,h,Q,i,D,\widetilde F)`


be a holonomic Newtonian model, $`1\leq k\leq\dim M`, and
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`, with
$`Q=f^{-1}(\{0\})`, $`i` the inclusion, and
$`\operatorname{rank}df_x=k` for every $`x\in Q`.
Suppose $`D=\mathcal E_Q` and
$`\widetilde F((t,(q,v_q)))=-dV_{i(q)}` for some
$`V\in C^\infty(M,\mathbb R)`. Then, for every $`q_0\in Q`,


$$`q_0\text{ is a constrained equilibrium}
\quad\Longleftrightarrow\quad
\exists!\,\lambda_0\in\mathbb R^k,\quad
 dV_{i(q_0)}=\sum_{\alpha=1}^k(\lambda_0)_\alpha df^\alpha_{i(q_0)}.`



:::aocm_links
[Paper, p. 83](/../output/pdf/aocm.pdf#page=83) · {bpref "lean:AOCM.HolonomicNewtonianModel.equilibrium_iff_multipliers"}[`HolonomicNewtonianModel.equilibrium_iff_multipliers`]
:::
::::

:::aocm_proof
By Proposition [11.34](/chapter-11/#paper-11-34), equilibrium is equivalent
to $`dV_{i(q_0)}\circ T_{q_0}i=0`.
Apply Proposition [11.24](/chapter-11/#paper-11-24).
:::

:::aocm_block "Remark" "" "" ""
For potential forces, constrained equilibrium requires criticality on
$`Q`, not minimality. This is the classical Lagrange-multiplier
criterion ([Marsden and Ratiu 1999](/references/#cite-marsden1999introduction), Theorems 8.3.1–8.3.2).
:::

::::aocm_block "Proposition" "11.36" "Constrained potential energy: second variation" "paper-11-36"
Let $`M` be a configuration manifold, $`1\leq k\leq\dim M`,
$`f=(f^1,\ldots,f^k)\in C^\infty(M,\mathbb R^k)`,
$`Q:=f^{-1}(\{0\})\ne\varnothing`, and $`i:Q\hookrightarrow M`
the inclusion. Suppose $`\operatorname{rank}df_x=k` for every $`x\in Q`.
Let $`h` be a mass metric on $`M`, $`V\in C^\infty(M,\mathbb R)`,
$`q_0\in Q`, and $`\lambda_0\in\mathbb R^k`, with


$$`dV_{i(q_0)}=\sum_\alpha(\lambda_0)_\alpha df^\alpha_{i(q_0)}.`


Put $`g:=i^*h`, $`U:=V\circ i`, and
$`W:=V-\sum_\alpha(\lambda_0)_\alpha f^\alpha`. Then


$$`\operatorname{Hess}_gU|_{q_0}(u,w)
=\operatorname{Hess}_hW|_{i(q_0)}(T_{q_0}i[u],T_{q_0}i[w])
\qquad(u,w\in T_{q_0}Q).`



:::aocm_links
[Paper, p. 84](/../output/pdf/aocm.pdf#page=84) · {bpref "lean:AOCM.HolonomicNewtonianModel.second_variation"}[`HolonomicNewtonianModel.second_variation`] · {bpref "lean:AOCM.HolonomicNewtonianModel.augmentedPotential_pullback"}[`HolonomicNewtonianModel.augmentedPotential_pullback`] · {bpref "lean:AOCM.HolonomicNewtonianModel.augmentedPotential_critical"}[`HolonomicNewtonianModel.augmentedPotential_critical`] · {bpref "lean:AOCM.MassMetric.hessian_pullback_of_critical"}[`MassMetric.hessian_pullback_of_critical`]
:::
::::

:::aocm_proof
We have $`W\circ i=U` and $`dW_{i(q_0)}=0`.
The second-derivative chain rule at a critical point eliminates the
second derivative of $`i`, giving the identity.
:::

::::aocm_block "Proposition" "11.37" "Potential energy: sufficient condition for a strict minimum" "paper-11-37"
Let $`Q` be a configuration manifold, $`g` a mass metric on $`Q`,
$`U\in C^\infty(Q,\mathbb R)`, and $`q_0\in Q`. Then


$$`\left.
\begin{aligned}
&dU_{q_0}=0,\\
&\forall w\in T_{q_0}Q\setminus\{0\},\quad
\operatorname{Hess}_gU|_{q_0}(w,w)>0
\end{aligned}
\right\}
\Longrightarrow\quad q_0\text{ is a strict local minimum of }U.`



:::aocm_links
[Paper, p. 84](/../output/pdf/aocm.pdf#page=84) · {bpref "lean:AOCM.MassMetric.hessian_minimum_test"}[`MassMetric.hessian_minimum_test`]
:::
::::

:::aocm_proof
At a critical point the metric Hessian is the ordinary chart Hessian.
Taylor's theorem gives the strict local minimum.
:::

::::aocm_block "Proposition" "11.38" "Potential energy: necessary second-order condition for a minimum" "paper-11-38"
Let $`Q` be a configuration manifold, $`g` a mass metric on $`Q`,
$`U\in C^\infty(Q,\mathbb R)`, and $`q_0\in Q` with $`dU_{q_0}=0`. Then


$$`q_0\text{ is a local minimum of }U
\quad\Longrightarrow\quad
\forall w\in T_{q_0}Q,\quad\operatorname{Hess}_gU|_{q_0}(w,w)\geq0.`



:::aocm_links
[Paper, p. 84](/../output/pdf/aocm.pdf#page=84) · {bpref "lean:AOCM.MassMetric.hessian_minimum_test"}[`MassMetric.hessian_minimum_test`]
:::
::::

:::aocm_proof
At the critical point $`q_0`, the Hessian on a tangent vector equals
the second derivative along a curve with that initial velocity.
A local minimum makes this derivative nonnegative.
:::

:::aocm_block "Remark" "" "" ""
The second-variation test classifies potential energy locally; it does
not by itself state a dynamical stability theorem.
:::
