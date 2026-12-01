import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "A. Supporting Geometry and Analysis" =>
%%%
tag := "chapter-a"
file := "chapter-a"
htmlSplit := .never
number := false
%%%

# Coordinate laws
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "A.1" "Coordinate covariance: transformation of acceleration" "paper-A-1"
Let $`Q` be a configuration manifold of dimension $`n`,
$`D\subseteq\mathcal E_Q` an evolution domain, and
$`\Gamma\in\operatorname{SODE}^1(D)`. Let
$`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^n` and
$`\psi:\mathcal U'\to\mathcal V'\subseteq\mathbb R^n` be charts of $`Q`, and put


$$`f:=\psi\circ\varphi^{-1}:
\varphi(\mathcal U\cap\mathcal U')\longrightarrow
\psi(\mathcal U\cap\mathcal U').`


For every $`z\in D` with $`\pi_D(z)\in\mathcal U\cap\mathcal U'`,
put $`(t,(x,u)):=\widehat\varphi(z)`. Let
$`a_\varphi\in C^1(\widehat D_\varphi,\mathbb R^n)` and
$`a_\psi\in C^1(\widehat D_\psi,\mathbb R^n)` be the coordinate acceleration
maps of $`\Gamma`.
Then


$$`a_\psi\bigl((t,(f(x),Df_xu))\bigr)
 =Df_xa_\varphi\bigl((t,(x,u))\bigr)+D^2f_x[u,u].`



:::aocm_links
[Paper, p. 107](/../output/pdf/aocm.pdf#page=107) · {bpref "lean:AOCM.ConfigurationChart.acceleration_transform"}[`ConfigurationChart.acceleration_transform`] · {bpref "lean:AOCM.ConfigurationChart.transition_state"}[`ConfigurationChart.transition_state`] · {bpref "lean:AOCM.Coordinates.transition_fderiv"}[`Coordinates.transition_fderiv`] · {bpref "lean:AOCM.ConfigurationChart.stateDerivative_change"}[`ConfigurationChart.stateDerivative_change`]
:::
::::

:::aocm_proof
The state transition is
$`\widehat f\bigl((t,(x,u))\bigr)=(t,(f(x),Df_xu))`.
For $`a:=a_\varphi\bigl((t,(x,u))\bigr)`, its differential satisfies


$$`D\widehat f_{(t,(x,u))}\bigl((1,(u,a))\bigr)
 =(1,(Df_xu,Df_xa+D^2f_x[u,u])).`


Thus the displayed transformation rule is exactly the condition that the local fields
represent the same tangent vector.
:::

::::aocm_block "Proposition" "A.2" "Gluing second-order fields" "paper-A-2"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`\mathcal A` a smooth atlas of $`Q`.
For each chart $`\varphi:\mathcal U\to\mathcal V` in $`\mathcal A`
with $`D_{\mathcal U}\ne\varnothing`, let
$`a_\varphi\in C^1(\widehat D_\varphi,\mathbb R^{\dim Q})`.
For every pair of charts
$`\varphi:\mathcal U\to\mathcal V`,
$`\psi:\mathcal U'\to\mathcal V'` in $`\mathcal A` with
$`D_{\mathcal U\cap\mathcal U'}\ne\varnothing`, put
$`f:=\psi\circ\varphi^{-1}` on their overlap and assume


$$`a_\psi((t,(f(x),Df_xu)))
 =Df_xa_\varphi((t,(x,u)))+D^2f_x[u,u]`


whenever $`(t,(x,u))\in\widehat\varphi(D_{\mathcal U\cap\mathcal U'})`.
Then there is a unique
$`\Gamma\in\operatorname{SODE}^1(D)` whose acceleration map in each
such chart $`\varphi` is the prescribed $`a_\varphi`.

:::aocm_links
[Paper, p. 107](/../output/pdf/aocm.pdf#page=107) · {bpref "lean:AOCM.CoordinateLawCover.existsUnique_law"}[`CoordinateLawCover.existsUnique_law`] · {bpref "lean:AOCM.CoordinateLawCover.law_acceleration"}[`CoordinateLawCover.law_acceleration`] · {bpref "lean:AOCM.CoordinateLawCover.compatible_iff_existsUnique_law"}[`CoordinateLawCover.compatible_iff_existsUnique_law`] · {bpref "lean:AOCM.CoordinateLawCover.ofLaw_reconstruct"}[`CoordinateLawCover.ofLaw_reconstruct`]
:::
::::

:::aocm_proof
Form each local field using the expression in Proposition [2.13](/chapter-2/#paper-2-13). The transition
calculation in Proposition [A.1](/chapter-a/#paper-A-1) makes these fields
agree on overlaps. They therefore glue uniquely on the open cover of
$`D`, and satisfy the defining conditions in Definition [2.11](/chapter-2/#paper-2-11).
:::

# Covariant acceleration
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "A.3" "Local formula for covariant acceleration" "paper-A-3"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`\nabla` a reference connection on $`Q`,
and $`\Gamma\in\operatorname{SODE}^1(D)`.
For a chart $`\varphi:\mathcal U\to\mathcal V` of $`Q` with
$`D_{\mathcal U}\ne\varnothing`, let
$`a_\varphi\in C^1(\widehat D_\varphi,\mathbb R^{\dim Q})` be the coordinate
acceleration of $`\Gamma`, and $`C^k_{ij}` the coefficients
of $`\nabla` in that chart. For $`\widehat z\in\widehat D_\varphi`, put
$`\widehat A_\varphi(\widehat z):=d\varphi_q[A_\nabla^\Gamma(z)]\in\mathbb R^{\dim Q}`,
where $`z:=\widehat\varphi^{-1}(\widehat z)` and $`q:=\pi_D(z)`.
For every $`(t,(x,u))\in\widehat D_\varphi` and
$`k\in\{1,\ldots,\dim Q\}`, its components satisfy


$$`\widehat A_\varphi^k\bigl((t,(x,u))\bigr)
 =a_\varphi^k\bigl((t,(x,u))\bigr)+\sum_{i,j}C^k_{ij}(x)u^iu^j.`



:::aocm_links
[Paper, p. 108](/../output/pdf/aocm.pdf#page=108) · {bpref "lean:AOCM.ReferenceConnection.lawAcceleration_components"}[`ReferenceConnection.lawAcceleration_components`] · {bpref "lean:AOCM.ReferenceConnection.lawAcceleration_coordinate_components"}[`ReferenceConnection.lawAcceleration_coordinate_components`] · {bpref "lean:AOCM.ReferenceConnection.localLawAcceleration_overlap"}[`ReferenceConnection.localLawAcceleration_overlap`]
:::
::::

:::aocm_proof
Fix $`z=(t,(q,v_q))\in D_{\mathcal U}`, and let $`\gamma_z`
be the maximal configuration motion used in
Definition [4.11](/chapter-4/#paper-4-11). Restrict it to a chart segment
around $`t`. Proposition [2.16](/chapter-2/#paper-2-16) gives its
coordinate second derivative as $`a_\varphi(\widehat\varphi(z))`.
Substitution into Proposition [4.4](/chapter-4/#paper-4-4) gives the formula.
:::

::::aocm_block "Proposition" "A.4" "Regularity of covariant field acceleration" "paper-A-4"
Let $`Q` be a configuration manifold, $`D\subseteq\mathbb R\times TQ`
an evolution domain, $`\nabla` a reference connection on $`Q`,
and $`\Gamma\in\operatorname{SODE}^1(D)`. Then


$$`\bigl[z\mapsto(\pi_D(z),A_\nabla^\Gamma(z))\bigr]\in C^1(D,TQ).`



:::aocm_links
[Paper, p. 108](/../output/pdf/aocm.pdf#page=108) · {bpref "lean:AOCM.ReferenceConnection.lawAcceleration_contMDiff"}[`ReferenceConnection.lawAcceleration_contMDiff`]
:::
::::

:::aocm_proof
Each term of the coordinate formula in
Proposition [A.3](/chapter-a/#paper-A-3) is $`C^1`.
:::

::::aocm_block "Proposition" "A.5" "Covariant acceleration along a motion" "paper-A-5"
Let $`Q` be a configuration manifold, $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`, and
$`\nabla` a reference connection on $`Q`.
For every nonempty open interval $`I\subseteq\mathbb R` and every
$`\gamma\in\operatorname{Mot}_{\mathscr E,Q}(I)`,


$$`A_\nabla^\Gamma(\ell_\gamma(t))=A_{\nabla,\gamma}(t)\qquad(t\in I).`



:::aocm_links
[Paper, p. 108](/../output/pdf/aocm.pdf#page=108) · {bpref "lean:AOCM.ReferenceConnection.lawAcceleration_on_motion"}[`ReferenceConnection.lawAcceleration_on_motion`] · {bpref "lean:AOCM.ConfigurationChart.motion_acceleration_eq_local"}[`ConfigurationChart.motion_acceleration_eq_local`]
:::
::::

:::aocm_proof
By Theorem [3.6](/chapter-3/#paper-3-6), $`\gamma` is
a restriction of the maximal configuration motion through
$`\ell_\gamma(t)`. Their covariant accelerations therefore agree
at $`t`.
:::

# Continuation at finite endpoints
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "A.6" "Uniform local existence" "paper-A-6"
An evolution model $`\mathscr E=(S,D,\Gamma)` has
_uniform local existence_ if and only if


$$`\begin{gathered}
\forall z_0\in D\ \exists V\subseteq D\text{ open}\ \exists\varepsilon>0,
\quad z_0\in V,\\
\forall z=(t,s)\in V\ \exists\eta\in\operatorname{Mot}_{\mathscr E}
 ((t-\varepsilon,t+\varepsilon)),\quad \eta(t)=z.
\end{gathered}`



:::aocm_links
[Paper, p. 108](/../output/pdf/aocm.pdf#page=108) · {bpref "lean:AOCM.EvolutionField.HasUniformLocalExistence"}[`EvolutionField.HasUniformLocalExistence`] · {bpref "lean:AOCM.EvolutionField.hasLocalExistence_of_uniform"}[`EvolutionField.hasLocalExistence_of_uniform`]
:::
::::

:::aocm_block "Remark" "" "" ""
Uniform local existence uses one interval radius for all initial states
in a neighborhood $`V`; the radius may depend on its center $`z_0`.
Local existence concerns each state separately.
:::

::::aocm_block "Proposition" "A.7" "Uniform local existence (\\(C^1\\) fields)" "paper-A-7"
An evolution model $`\mathscr E=(S,D,\Gamma)` with
$`\Gamma\in\mathfrak X^1(D)` has uniform local existence.

:::aocm_links
[Paper, p. 108](/../output/pdf/aocm.pdf#page=108) · {bpref "lean:AOCM.exists_uniform_coordinate_curves"}[`exists_uniform_coordinate_curves`] · {bpref "lean:AOCM.exists_uniform_manifold_curves"}[`exists_uniform_manifold_curves`] · {bpref "lean:AOCM.exists_uniform_curves_on_compact"}[`exists_uniform_curves_on_compact`]
:::
::::

:::aocm_proof
Choose a coordinate neighborhood with compact closure around an
initial state. The coordinate field and its derivative are bounded
on a smaller closed ball. The local existence estimate therefore
gives a common positive lifetime for initial points in a still
smaller ball. Applying the estimate in both time directions and
using Proposition [2.7](/chapter-2/#paper-2-7) gives the required
normalized motions.
:::

::::aocm_block "Proposition" "A.8" "Continuation criterion: escape from compact subsets" "paper-A-8"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model with
uniform local existence, $`I\subseteq\mathbb R` a nonempty open interval,
and $`\eta\in\operatorname{Mot}_{\mathscr E}(I)` a maximal motion.
For every $`b\in\partial I\subseteq\mathbb R` and every compact $`K\subseteq D`,


$$`\exists\delta>0\ \forall t\in I,\qquad
|t-b|<\delta\ \Longrightarrow\ \eta(t)\notin K.`



:::aocm_links
[Paper, p. 109](/../output/pdf/aocm.pdf#page=109) · {bpref "lean:AOCM.EvolutionModel.Motion.escapes_compact_at_upper_bound"}[`EvolutionModel.Motion.escapes_compact_at_upper_bound`] · {bpref "lean:AOCM.EvolutionModel.Motion.escapes_compact_at_lower_bound"}[`EvolutionModel.Motion.escapes_compact_at_lower_bound`] · {bpref "lean:AOCM.EvolutionModel.Motion.escapes_compact_near_sup"}[`EvolutionModel.Motion.escapes_compact_near_sup`] · {bpref "lean:AOCM.EvolutionModel.Motion.escapes_compact_near_inf"}[`EvolutionModel.Motion.escapes_compact_near_inf`]
:::
::::

:::aocm_proof
The claim is immediate if $`K=\varnothing`. Otherwise, uniform local
existence and a finite cover of $`K` supply $`\varepsilon>0` for which
every initial state $`(t,s)\in K` has a motion on
$`(t-\varepsilon,t+\varepsilon)`.
Suppose $`b` is the upper endpoint. If $`t\in I`,
$`b-\varepsilon<t`, and $`\eta(t)\in K`, start such
a motion at $`\eta(t)`. The overlap argument in
Theorem [3.3](/chapter-3/#paper-3-3) joins it to $`\eta` and extends the motion
past $`b`, contradicting maximality. Take $`\delta=\varepsilon`.
The backward local existence interval gives the same conclusion
when $`b` is the lower endpoint.
:::

:::aocm_block "Remark" "" "" ""
The $`C^1` criterion above supplies the hypothesis for all mechanical
models constructed here. Local Lipschitz bounds in the charts
of Definition [2.8](/chapter-2/#paper-2-8) also supply a uniform
local lifetime by the same bounded-ball construction.
For continuous finite-dimensional fields, the Peano local-existence
estimate also gives uniform short lifetimes ([Teschl 2012](/references/#cite-teschl2012ode), Theorem 2.19).
Uniform local existence is not a defining condition of an evolution
model; the continuation criterion assumes it explicitly.
:::

# Kinetic-energy balance without metric compatibility
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "A.9" "Kinetic-energy balance (general connection)" "paper-A-9"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model, and set
$`\Gamma:=\Gamma_{g,\nabla,F}`.
Then, for every $`z=(t,(q,v_q))\in D`,


$$`(\Gamma K_g)(z)
 =P_F(z)+\tfrac12(\nabla_{v_q}g)_q(v_q,v_q).`



:::aocm_links
[Paper, p. 109](/../output/pdf/aocm.pdf#page=109) · {bpref "lean:AOCM.NewtonianModel.general_kinetic_balance"}[`NewtonianModel.general_kinetic_balance`] · {bpref "lean:AOCM.ReferenceConnection.metricDerivative_product_rule"}[`ReferenceConnection.metricDerivative_product_rule`] · {bpref "lean:AOCM.ReferenceConnection.metricDerivative_eq_extend"}[`ReferenceConnection.metricDerivative_eq_extend`] · {bpref "lean:AOCM.ReferenceConnection.metricDerivative_eq_zero_iff"}[`ReferenceConnection.metricDerivative_eq_zero_iff`] · {bpref "lean:AOCM.MassMetric.general_kinetic_rate"}[`MassMetric.general_kinetic_rate`] · {bpref "lean:AOCM.MassMetric.general_work_energy_on_motion"}[`MassMetric.general_work_energy_on_motion`]
:::
::::

:::aocm_proof
Fix $`z_0=(t_0,(q_0,v_{q_0}))\in D`. Local existence for
$`\mathscr E_{\mathcal M_F}` and
Proposition [4.18](/chapter-4/#paper-4-18) supply a native
motion $`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)` with
$`\ell_\gamma(t_0)=z_0`. For $`t\in I`, put
$`q:=\gamma(t)` and $`v_q:=\dot\gamma(t)`.
The covariant product rule ([Lee 2018](/references/#cite-lee2018riemannian), Chapter 4) and
the native Newtonian law give


$$`\begin{aligned}
\frac{d}{dt}(K_g\circ\ell_\gamma)(t)
 &=g_q(A_{\nabla,\gamma}(t),v_q)
   +\tfrac12(\nabla_{v_q}g)_q(v_q,v_q)\\
 &=F(\ell_\gamma(t))[v_q]
   +\tfrac12(\nabla_{v_q}g)_q(v_q,v_q).
\end{aligned}`


By the motion correspondence, $`\dot\ell_\gamma=\Gamma\circ\ell_\gamma`,
so the left side is $`(\Gamma K_g)(\ell_\gamma(t))`.
Evaluating at $`t_0` proves the identity at the arbitrary state $`z_0`.
:::
