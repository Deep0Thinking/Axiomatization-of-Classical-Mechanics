import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "10. Cotangent Hamiltonian Mechanics and Correspondences" =>
%%%
tag := "chapter-10"
file := "chapter-10"
htmlSplit := .never
number := false
%%%

# Cotangent geometry
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "10.1" "Cotangent phase space" "paper-10-1"
For a configuration manifold $`Q`, its _cotangent phase space_ is


$$`\mathcal P_Q:=T^*Q=\{(q,p_q):q\in Q,\ p_q\in T_q^*Q\},`


with its standard smooth cotangent-bundle structure
([Lee 2013](/references/#cite-lee2013smooth), Chapter 11).

:::aocm_links
[Paper, p. 63](/../output/pdf/aocm.pdf#page=63) · {bpref "lean:AOCM.ConfigurationManifold.PhaseSpace"}[`ConfigurationManifold.PhaseSpace`]
:::
::::

::::aocm_block "Definition" "10.2" "Cotangent projection" "paper-10-2"
For a configuration manifold $`Q`, the _cotangent projection_ is


$$`\rho_Q:\mathcal P_Q\to Q,\qquad\rho_Q((q,p_q)):=q.`



:::aocm_links
[Paper, p. 63](/../output/pdf/aocm.pdf#page=63) · {bpref "lean:AOCM.ConfigurationManifold.phaseProjection"}[`ConfigurationManifold.phaseProjection`]
:::
::::

::::aocm_block "Definition" "10.3" "Induced cotangent coordinates" "paper-10-3"
Let $`Q` be a configuration manifold and
$`\varphi:U\to V\subseteq\mathbb R^n` a configuration chart of $`Q`.
Its _induced cotangent chart_ is


$$`\varphi_{\mathrm{cot}}:\rho_Q^{-1}(U)\to V\times\mathbb R^n,\qquad
\varphi_{\mathrm{cot}}((q,p_q))
 :=\left(\varphi(q),\bigl(p_q[\partial_{x^i}|_q]\bigr)_{i=1}^n\right).`


Write $`(x,p)=\varphi_{\mathrm{cot}}(\zeta)` for the
_induced cotangent coordinates_ of $`\zeta\in\rho_Q^{-1}(U)`.

:::aocm_links
[Paper, p. 63](/../output/pdf/aocm.pdf#page=63) · {bpref "lean:AOCM.ConfigurationChart.cotangentChart"}[`ConfigurationChart.cotangentChart`] · {bpref "lean:AOCM.ConfigurationChart.cotangentChart_spec"}[`ConfigurationChart.cotangentChart_spec`]
:::
::::

:::aocm_block "Notation" "" "Differential forms" "sec-forms"
Write $`d`, $`\wedge`, and $`f^*` for the exterior derivative,
exterior product, and pullback of forms. A two-form is symplectic
when it is closed and nondegenerate
([Lee 2013](/references/#cite-lee2013smooth), Chapters 14–15).
:::

::::aocm_block "Definition" "10.4" "Liouville one-form" "paper-10-4"
Let $`Q` be a configuration manifold.
The _Liouville one-form_ on $`\mathcal P_Q` is the smooth
one-form $`\theta_Q` defined by


$$`(\theta_Q)_\zeta(W_\zeta):=p_q[T_\zeta\rho_Q(W_\zeta)],
\qquad \zeta=(q,p_q)\in\mathcal P_Q,\quad
W_\zeta\in T_\zeta\mathcal P_Q.`



:::aocm_links
[Paper, p. 64](/../output/pdf/aocm.pdf#page=64) · {bpref "lean:AOCM.Canonical.liouville"}[`Canonical.liouville`]
:::
::::

::::aocm_block "Definition" "10.5" "Canonical two-form" "paper-10-5"
Let $`Q` be a configuration manifold.
The _canonical two-form_ on $`\mathcal P_Q` is


$$`\omega_Q:=-d\theta_Q.`



:::aocm_links
[Paper, p. 64](/../output/pdf/aocm.pdf#page=64) · {bpref "lean:AOCM.Canonical.form"}[`Canonical.form`] · {bpref "lean:AOCM.Canonical.form_chart_independent"}[`Canonical.form_chart_independent`]
:::
::::

::::aocm_block "Proposition" "10.6" "Canonical two-form (cotangent coordinates)" "paper-10-6"
Let $`Q` be a configuration manifold,
$`\varphi:U\to V\subseteq\mathbb R^n` a chart of $`Q`, and
$`(x,p)` its induced cotangent coordinates on $`\rho_Q^{-1}(U)`.
Then


$$`\omega_Q|_{\rho_Q^{-1}(U)}=\sum_{i=1}^n dx^i\wedge dp_i.`



:::aocm_links
[Paper, p. 64](/../output/pdf/aocm.pdf#page=64) · {bpref "lean:AOCM.Canonical.coordinate_form"}[`Canonical.coordinate_form`] · {bpref "lean:AOCM.Canonical.formInChart_apply"}[`Canonical.formInChart_apply`]
:::
::::

:::aocm_proof
A tangent vector with components $`(a,b)` projects to $`a`.
Thus the Liouville pairing is $`\sum_i p_i a^i`. Apply $`-d`
to obtain the formula for $`\omega_Q`.
:::

::::aocm_block "Proposition" "10.7" "Canonical symplectic structure" "paper-10-7"
For every configuration manifold $`Q`, the canonical two-form
$`\omega_Q` is symplectic on $`\mathcal P_Q`.

:::aocm_links
[Paper, p. 64](/../output/pdf/aocm.pdf#page=64) · {bpref "lean:AOCM.Canonical.closed"}[`Canonical.closed`] · {bpref "lean:AOCM.Canonical.nondegenerate"}[`Canonical.nondegenerate`] · {bpref "lean:AOCM.Canonical.alternating"}[`Canonical.alternating`] · {bpref "lean:AOCM.Canonical.form_smooth"}[`Canonical.form_smooth`] · {bpref "lean:AOCM.Canonical.form_regular"}[`Canonical.form_regular`]
:::
::::

:::aocm_proof
Closedness follows from $`d^2=0`. By
Proposition [10.6](/chapter-10/#paper-10-6),
$`\omega_Q((a,b),(c,d))=\sum_i(a^id_i-b_ic^i)`.
If this vanishes for all $`(c,d)`, testing $`(c,0)` and $`(0,d)`
gives $`b=0` and $`a=0`. Thus the form is nondegenerate.
:::

:::aocm_block "Remark" "" "" ""
The cotangent bundle carries this structure without a mass metric or a
force law. The Liouville form pairs momentum with the configuration
part of a state variation. The construction and signs follow
([Cannas da Silva 2001](/references/#cite-cannas2006symplectic), Sections 2.1–2.3).
It supplies phase-space geometry; choosing an evolution requires a
Hamiltonian as additional data.
:::

# Hamiltonians and phase histories
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "10.8" "Hamiltonian" "paper-10-8"
Let $`Q` be a configuration manifold and
$`\Omega\subseteq\mathbb R\times\mathcal P_Q` nonempty and open.
A _smooth Hamiltonian on $`\Omega`_ is a function
$`H\in C^\infty(\Omega,\mathbb R)`.

:::aocm_links
[Paper, p. 64](/../output/pdf/aocm.pdf#page=64) · {bpref "lean:AOCM.Hamiltonian"}[`Hamiltonian`] · {bpref "lean:AOCM.PhaseDomain"}[`PhaseDomain`]
:::
::::

::::aocm_block "Definition" "10.9" "Admissible phase history" "paper-10-9"
Let $`Q` be a configuration manifold,
$`\Omega\subseteq\mathbb R\times\mathcal P_Q` an evolution domain, and
$`I\subseteq\mathbb R` a nonempty open interval.
The _admissible phase histories in $`\Omega` on $`I`_ form


$$`\operatorname{Adm}_{\Omega}^{\mathrm{ph}}(I):=
\{\sigma\in C^1(I,\mathcal P_Q):
\forall t\in I,\ (t,\sigma(t))\in\Omega\}.`



:::aocm_links
[Paper, p. 64](/../output/pdf/aocm.pdf#page=64) · {bpref "lean:AOCM.Hamiltonian.AdmissibleHistory"}[`Hamiltonian.AdmissibleHistory`]
:::
::::

::::aocm_block "Definition" "10.10" "Time–phase lift" "paper-10-10"
Let $`Q` be a configuration manifold,
$`\Omega\subseteq\mathbb R\times\mathcal P_Q` an evolution domain,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\sigma\in\operatorname{Adm}_{\Omega}^{\mathrm{ph}}(I)`.
The _time–phase lift of $`\sigma`_ is


$$`\eta_\sigma:I\to\Omega,\qquad\eta_\sigma(t):=(t,\sigma(t)).`



:::aocm_links
[Paper, p. 64](/../output/pdf/aocm.pdf#page=64) · {bpref "lean:AOCM.CotangentHamiltonianModel.liftHistory"}[`CotangentHamiltonianModel.liftHistory`]
:::
::::

# Cotangent Hamiltonian formulation
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "10.11" "Hamiltonian principle: Hamilton's equations (symplectic form)" "paper-10-11"
Let $`Q` be a configuration manifold,
$`\Omega\subseteq\mathbb R\times\mathcal P_Q` an evolution domain,
$`H\in C^\infty(\Omega,\mathbb R)`,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\sigma\in\operatorname{Adm}_{\Omega}^{\mathrm{ph}}(I)`.
The history $`\sigma` satisfies the _Hamiltonian principle for $`H`_
if and only if


$$`\forall t\in I\ \forall w\in T_{\sigma(t)}\mathcal P_Q,\qquad
(\omega_Q)_{\sigma(t)}(\dot\sigma(t),w)
=d_{\mathcal P_Q}H((t,\sigma(t)))[w].`



:::aocm_links
[Paper, p. 65](/../output/pdf/aocm.pdf#page=65) · {bpref "lean:AOCM.HamiltonianPrinciple"}[`HamiltonianPrinciple`]
:::
::::

::::aocm_block "Definition" "10.12" "Cotangent Hamiltonian model" "paper-10-12"
A _cotangent Hamiltonian model_ is a tuple
$`\mathcal M_H=(Q,\Omega,H)` with


$$`\begin{aligned}
&Q\text{ a configuration manifold},\\
&\Omega\subseteq\mathbb R\times\mathcal P_Q\text{ an evolution domain},\\
&H\in C^\infty(\Omega,\mathbb R).
\end{aligned}`


Its principle is the Hamiltonian principle.

:::aocm_links
[Paper, p. 65](/../output/pdf/aocm.pdf#page=65) · {bpref "lean:AOCM.CotangentHamiltonianModel"}[`CotangentHamiltonianModel`] · {bpref "lean:AOCM.CotangentHamiltonianModel.IsMotion"}[`CotangentHamiltonianModel.IsMotion`]
:::
::::

::::aocm_block "Definition" "10.13" "Hamiltonian motion" "paper-10-13"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model and
$`I\subseteq\mathbb R` a nonempty open interval.
The _Hamiltonian motions of $`\mathcal M_H` on $`I`_ form


$$`\operatorname{Mot}_{\mathcal M_H}(I):=
\left\{\sigma\in\operatorname{Adm}_{\Omega}^{\mathrm{ph}}(I):
\forall t\in I,\quad
(\omega_Q)_{\sigma(t)}(\dot\sigma(t),\cdot)
=d_{\mathcal P_Q}H((t,\sigma(t)))\right\}.`



:::aocm_links
[Paper, p. 65](/../output/pdf/aocm.pdf#page=65) · {bpref "lean:AOCM.CotangentHamiltonianModel.IsMotion"}[`CotangentHamiltonianModel.IsMotion`] · {bpref "lean:AOCM.CotangentHamiltonianModel.Motion"}[`CotangentHamiltonianModel.Motion`] · {bpref "lean:AOCM.Hamiltonian.SatisfiesSymplecticEquation"}[`Hamiltonian.SatisfiesSymplecticEquation`]
:::
::::

:::aocm_block "Remark" "" "" ""
The symplectic equation is the physical law of the Hamiltonian model.
It uses the supplied Hamiltonian and canonical form without assuming
an evolution field, a Lagrangian, or a mass metric. Nondegeneracy of
$`\omega_Q` will determine the field; it does not supply the
Hamiltonian or establish the physical applicability of this law.
:::

:::aocm_block "Notation" "" "Hamiltonian realization" "not-hamiltonian-realization"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model and
$`\mathscr E=(\mathcal P_Q,\Omega,\Gamma)` an evolution model.
For every nonempty open interval $`I\subseteq\mathbb R`, put


$$`\ell_I:\operatorname{Mot}_{\mathcal M_H}(I)\to C^1(I,\Omega),
\qquad\ell_I(\sigma):=\eta_\sigma.`


Write


$$`\mathscr E\mathrel{⤇} \mathcal M_H
\quad\Longleftrightarrow\quad
\mathscr E\mathrel{⤇}_{\ell}(\operatorname{Mot}_{\mathcal M_H}(I))_I,
\qquad\ell:=(\ell_I)_I.`


:::

# Hamiltonian dynamics
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "10.14" "Hamiltonian vector field" "paper-10-14"
Let $`Q` be a configuration manifold, $`O\subseteq\mathcal P_Q`
open, and $`h\in C^\infty(O,\mathbb R)`. For $`\zeta\in O`, put


$$`(\omega_Q|_O)_\zeta^\flat:T_\zeta O\to T_\zeta^*O,
\qquad v\mapsto(\omega_Q|_O)_\zeta(v,\cdot).`


The _Hamiltonian vector field of $`h`_ is
$`X_h\in\mathfrak X^\infty(O)` defined by


$$`X_h(\zeta):=\bigl((\omega_Q|_O)_\zeta^\flat\bigr)^{-1}(dh_\zeta)
\qquad(\zeta\in O).`



:::aocm_links
[Paper, p. 66](/../output/pdf/aocm.pdf#page=66) · {bpref "lean:AOCM.Canonical.field"}[`Canonical.field`] · {bpref "lean:AOCM.Canonical.field_characterization"}[`Canonical.field_characterization`] · {bpref "lean:AOCM.Canonical.field_unique"}[`Canonical.field_unique`] · {bpref "lean:AOCM.Canonical.field_smooth"}[`Canonical.field_smooth`] · {bpref "lean:AOCM.Hamiltonian.field"}[`Hamiltonian.field`] · {bpref "lean:AOCM.Canonical.sharp_smooth"}[`Canonical.sharp_smooth`] · {bpref "lean:AOCM.Canonical.differential_smooth"}[`Canonical.differential_smooth`]
:::
::::

:::aocm_proof
By Proposition [10.7](/chapter-10/#paper-10-7), the canonical form
is nondegenerate, so every displayed linear map is invertible.
In cotangent coordinates its matrix and inverse are constant, while
$`dh` has smooth components. Thus $`X_h` is smooth.
The inverse identity gives


$$`(\omega_Q|_O)_\zeta(X_h(\zeta),W_\zeta)=dh_\zeta[W_\zeta]
\qquad(\zeta\in O,\ W_\zeta\in T_\zeta O).`


Nondegeneracy makes $`X_h` the unique field satisfying this identity.
:::

::::aocm_block "Proposition" "10.15" "Hamiltonian motion: symplectic and vector-field equations" "paper-10-15"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian
model, let $`I\subseteq\mathbb R` be a nonempty open interval, and let
$`\sigma\in\operatorname{Adm}_{\Omega}^{\mathrm{ph}}(I)`. Then


$$`\sigma\in\operatorname{Mot}_{\mathcal M_H}(I)
\quad\Longleftrightarrow\quad
\forall t\in I,\quad
\dot\sigma(t)=X_{H_t}(\sigma(t)).`



:::aocm_links
[Paper, p. 66](/../output/pdf/aocm.pdf#page=66) · {bpref "lean:AOCM.Hamiltonian.isMotion_iff_symplecticEquation"}[`Hamiltonian.isMotion_iff_symplecticEquation`] · {bpref "lean:AOCM.Hamiltonian.eq_field_iff_symplecticEquation"}[`Hamiltonian.eq_field_iff_symplecticEquation`]
:::
::::

:::aocm_proof
At each $`(t,\sigma(t))`, the Hamiltonian vector field is the
unique vector satisfying the symplectic equation, by nondegeneracy
of the canonical form. Apply this characterization to
$`\dot\sigma(t)`.
:::

::::aocm_block "Definition" "10.16" "Extended Hamiltonian field" "paper-10-16"
Let $`Q` be a configuration manifold,
$`\Omega\subseteq\mathbb R\times\mathcal P_Q` an evolution domain, and
$`H\in C^\infty(\Omega,\mathbb R)`.
Under the product-tangent identification
$`T_{(t,\zeta)}\Omega\cong T_t\mathbb R\times T_\zeta\mathcal P_Q`,
the _extended Hamiltonian field of $`H`_ is


$$`\widehat X_H((t,\zeta))
:=\bigl(\mathbf1_t,X_{H_t}(\zeta)\bigr)
\in T_{(t,\zeta)}\Omega
\qquad((t,\zeta)\in\Omega).`



:::aocm_links
[Paper, p. 66](/../output/pdf/aocm.pdf#page=66) · {bpref "lean:AOCM.Hamiltonian.evolutionField"}[`Hamiltonian.evolutionField`]
:::
::::

::::aocm_block "Proposition" "10.17" "Hamiltonian evolution field" "paper-10-17"
Let $`Q` be a configuration manifold,
$`\Omega\subseteq\mathbb R\times\mathcal P_Q` an evolution domain,
$`H\in C^\infty(\Omega,\mathbb R)`, and
$`\operatorname{pr}_2:\Omega\to\mathcal P_Q` the phase projection.
The extended field $`\widehat X_{H}` is the unique smooth
evolution field $`\Gamma` on $`\Omega` satisfying


$$`T_z\operatorname{pr}_2[\Gamma(z)]=X_{H_t}(\zeta)
\qquad\bigl(z=(t,\zeta)\in\Omega\bigr).`



:::aocm_links
[Paper, p. 67](/../output/pdf/aocm.pdf#page=67) · {bpref "lean:AOCM.Hamiltonian.liftedField_smooth"}[`Hamiltonian.liftedField_smooth`] · {bpref "lean:AOCM.Hamiltonian.evolutionField_time_component"}[`Hamiltonian.evolutionField_time_component`] · {bpref "lean:AOCM.Hamiltonian.evolutionField_phase_component"}[`Hamiltonian.evolutionField_phase_component`] · {bpref "lean:AOCM.Hamiltonian.eq_evolutionField_of_phase_component"}[`Hamiltonian.eq_evolutionField_of_phase_component`] · {bpref "lean:AOCM.Hamiltonian.existsUnique_evolutionField"}[`Hamiltonian.existsUnique_evolutionField`]
:::
::::

:::aocm_proof
In an induced cotangent chart $`\varphi_{\mathrm{cot}}`, write


$$`H_\varphi((t,(x,p)))
 :=H\bigl((t,\varphi_{\mathrm{cot}}^{-1}((x,p)))\bigr)`


on the corresponding coordinate domain. The extended field has components


$$`\left(1,\left(
\left(\frac{\partial H_\varphi}{\partial p_i}\right)_{i=1}^{\dim Q},
\left(-\frac{\partial H_\varphi}{\partial x^i}\right)_{i=1}^{\dim Q}
\right)\right).`


They are smooth jointly in time and phase coordinates because
$`H` is smooth on $`\Omega`.
The time component is one, so
$`T_z\tau_\Omega[\widehat X_{H}(z)]=\mathbf 1_t`
for every $`z=(t,\zeta)\in\Omega`.

The phase projection of $`\widehat X_{H}` is
$`X_{H_t}` by construction. Any evolution field satisfying
the displayed condition has this same phase component and the same
unit time component. The product tangent identification therefore
makes it equal to $`\widehat X_{H}` at every state.
:::

::::aocm_block "Theorem" "10.18" "Hamiltonian realization" "paper-10-18"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model.
The field $`\widehat X_H` is the unique evolution field
$`\Gamma` on $`\Omega` satisfying


$$`\mathscr E=(\mathcal P_Q,\Omega,\Gamma)\text{ is an evolution model},
\qquad\mathscr E\mathrel{⤇}\mathcal M_H.`



:::aocm_links
[Paper, p. 67](/../output/pdf/aocm.pdf#page=67) · {bpref "lean:AOCM.CotangentHamiltonianModel.toEvolutionModel_motion_iff"}[`CotangentHamiltonianModel.toEvolutionModel_motion_iff`] · {bpref "lean:AOCM.CotangentHamiltonianModel.realizes"}[`CotangentHamiltonianModel.realizes`] · {bpref "lean:AOCM.CotangentHamiltonianModel.realizesModel"}[`CotangentHamiltonianModel.realizesModel`] · {bpref "lean:AOCM.CotangentHamiltonianModel.realization_unique"}[`CotangentHamiltonianModel.realization_unique`] · {bpref "lean:AOCM.CotangentHamiltonianModel.existsUnique_realization"}[`CotangentHamiltonianModel.existsUnique_realization`]
:::
::::

:::aocm_proof
Proposition [10.17](/chapter-10/#paper-10-17) supplies a smooth
clock-normalized field on the state manifold $`\mathcal P_Q`.
Theorem [2.10](/chapter-2/#paper-2-10) makes
$`\mathscr E=(\mathcal P_Q,\Omega,\widehat X_{H})`
an evolution model. For an admissible phase history $`\sigma`,


$$`\dot\eta_\sigma(t)=\widehat X_{H}(\eta_\sigma(t))
\quad\Longleftrightarrow\quad
\dot\sigma(t)=X_{H_t}(\sigma(t)).`


Proposition [10.15](/chapter-10/#paper-10-15) identifies the right
side with the Hamiltonian principle. Conversely, time normalization
writes each evolution motion uniquely as $`\eta(t)=(t,\sigma(t))`,
and projection gives the same equation. Hence
$`\ell_I(\operatorname{Mot}_{\mathcal M_H}(I))=
\operatorname{Mot}_{\mathscr E}(I)`.
Proposition [2.21](/chapter-2/#paper-2-21) proves uniqueness.
:::

::::aocm_block "Definition" "10.19" "Associated evolution model (cotangent Hamiltonian)" "paper-10-19"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model.
Its _associated evolution model_ is the unique realization from
Theorem [10.18](/chapter-10/#paper-10-18):


$$`\mathscr E_{\mathcal M_H}:=(\mathcal P_Q,\Omega,\widehat X_{H}).`



:::aocm_links
[Paper, p. 67](/../output/pdf/aocm.pdf#page=67) · {bpref "lean:AOCM.CotangentHamiltonianModel.toEvolutionModel"}[`CotangentHamiltonianModel.toEvolutionModel`] · {bpref "lean:AOCM.CotangentHamiltonianModel.toEvolutionModel_field"}[`CotangentHamiltonianModel.toEvolutionModel_field`]
:::
::::

::::aocm_block "Proposition" "10.20" "Hamiltonian–evolution motion correspondence" "paper-10-20"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model and
$`\operatorname{pr}_2:\Omega\to\mathcal P_Q` the phase projection.
For every nonempty open interval $`I\subseteq\mathbb R`,


$$`\operatorname{Mot}_{\mathcal M_H}(I)
\xrightarrow{\ \sim\ }\operatorname{Mot}_{\mathscr E_{\mathcal M_H}}(I),
\qquad \sigma\longmapsto\eta_\sigma,`


with inverse $`\eta\mapsto\operatorname{pr}_2\circ\eta`.

:::aocm_links
[Paper, p. 67](/../output/pdf/aocm.pdf#page=67) · {bpref "lean:AOCM.CotangentHamiltonianModel.motionEquiv_bijective"}[`CotangentHamiltonianModel.motionEquiv_bijective`] · {bpref "lean:AOCM.CotangentHamiltonianModel.motionEquiv_curve"}[`CotangentHamiltonianModel.motionEquiv_curve`]
:::
::::

:::aocm_proof
Theorem [10.18](/chapter-10/#paper-10-18) and
Proposition [2.18](/chapter-2/#paper-2-18) give the bijection.
Projection recovers the original history, giving the stated inverse.
:::

::::aocm_block "Proposition" "10.21" "Maximality under Hamiltonian realization" "paper-10-21"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\sigma\in\operatorname{Mot}_{\mathcal M_H}(I)`.
The lift $`\eta_\sigma` is maximal for $`\mathscr E_{\mathcal M_H}`
if and only if


$$`\begin{gathered}
\forall J\supseteq I\text{ nonempty open interval},\quad
\forall\widetilde\sigma\in\operatorname{Mot}_{\mathcal M_H}(J),\\
\widetilde\sigma|_I=\sigma\quad\Longrightarrow\quad J=I.
\end{gathered}`



:::aocm_links
[Paper, p. 68](/../output/pdf/aocm.pdf#page=68) · {bpref "lean:AOCM.CotangentHamiltonianModel.motionEquiv_isMaximal_iff"}[`CotangentHamiltonianModel.motionEquiv_isMaximal_iff`] · {bpref "lean:AOCM.CotangentHamiltonianModel.motionEquiv_extends_iff"}[`CotangentHamiltonianModel.motionEquiv_extends_iff`] · {bpref "lean:AOCM.CotangentHamiltonianModel.motionEquiv_restrict"}[`CotangentHamiltonianModel.motionEquiv_restrict`]
:::
::::

:::aocm_proof
The lift and inverse of Proposition [10.20](/chapter-10/#paper-10-20)
commute with restriction. They therefore send proper extensions to
proper extensions in both directions.
:::

:::aocm_block "Remark" "" "" ""
The cotangent construction does not require a mass metric, a
Lagrangian, or a second-order field on $`TQ`. It uses the canonical
cotangent symplectic form and does not define a model on every
symplectic manifold.
:::

:::aocm_block "Remark" "" "" ""
Theorem [3.3](/chapter-3/#paper-3-3), the first-integral criterion, and
Proposition [A.8](/chapter-a/#paper-A-8) apply to the associated Hamiltonian
evolution model.
:::

::::aocm_block "Proposition" "10.22" "Hamilton's equations (canonical coordinates)" "paper-10-22"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian
model, let $`I\subseteq\mathbb R` be a nonempty open interval, and let
$`\sigma\in\operatorname{Adm}_{\Omega}^{\mathrm{ph}}(I)`.
Then $`\sigma\in\operatorname{Mot}_{\mathcal M_H}(I)` if and only if
the following holds:
for every configuration chart $`\varphi:U\to V` and every nonempty
open interval $`J\subseteq I` with $`(\rho_Q\circ\sigma)(J)\subseteq U`,
let $`(\xi,\varpi)` be the expression of $`\sigma|_J` in the induced
cotangent chart, and write
$`H_\varphi((t,(x,p))):=
H((t,\varphi_{\mathrm{cot}}^{-1}((x,p))))`.
For every $`t\in J` and $`i=1,\ldots,\dim Q`,


$$`\dot\xi^i(t)=\frac{\partial H_\varphi}{\partial p_i}
 ((t,(\xi(t),\varpi(t)))),\qquad
\dot\varpi_i(t)=-\frac{\partial H_\varphi}{\partial x^i}
 ((t,(\xi(t),\varpi(t)))).`



:::aocm_links
[Paper, p. 68](/../output/pdf/aocm.pdf#page=68) · {bpref "lean:AOCM.Hamiltonian.motion_iff_coordinates"}[`Hamiltonian.motion_iff_coordinates`] · {bpref "lean:AOCM.Canonical.eq_sharp_iff_coordinates"}[`Canonical.eq_sharp_iff_coordinates`] · {bpref "lean:AOCM.Hamiltonian.phaseDifferential_chart"}[`Hamiltonian.phaseDifferential_chart`] · {bpref "lean:AOCM.Hamiltonian.field_iff_coordinates"}[`Hamiltonian.field_iff_coordinates`]
:::
::::

:::aocm_proof
Writing $`X_{H_t}` with components $`(a,b)`, its defining
identity is $`\sum_i(a^i dp_i-b_i dx^i)=d H_t`.
Thus $`a^i=H_{\varphi,p_i}` and
$`b_i=-H_{\varphi,x^i}`.
Proposition [10.15](/chapter-10/#paper-10-15) then gives the
motion criterion.
:::

::::aocm_block "Example" "" "Hamiltonian evolution with singular momentum Hessian" "paper-10-ex1"
Let $`Q=\mathbb R`, $`\Omega=\mathbb R\times T^*\mathbb R`, and, in canonical
coordinates, set $`H((t,(x,p)))=x`.
For a phase history with coordinate functions $`(\xi,\varpi)`,
Hamilton's equations are $`\dot\xi=0` and $`\dot\varpi=-1`.
For every initial state $`(t_0,(x_0,p_0))\in\Omega`, the unique global
Hamiltonian motion has coordinates


$$`\xi(t)=x_0,\qquad \varpi(t)=p_0-(t-t_0),\qquad t\in\mathbb R.`


These formulas satisfy the equations and the initial condition, so
the associated evolution model is complete. The momentum Hessian
$`\partial_p^2H` vanishes, and the velocity rule
$`\dot\xi=0` cannot recover momentum. Thus this Hamiltonian
construction requires no invertibility of that rule.

:::aocm_links
[Paper, p. 68](/../output/pdf/aocm.pdf#page=68) · {bpref "lean:AOCM.PositionHamiltonian.hamiltonian_apply"}[`PositionHamiltonian.hamiltonian_apply`] · {bpref "lean:AOCM.PositionHamiltonian.field_coordinates"}[`PositionHamiltonian.field_coordinates`] · {bpref "lean:AOCM.PositionHamiltonian.history_isMotion"}[`PositionHamiltonian.history_isMotion`] · {bpref "lean:AOCM.PositionHamiltonian.motion_coordinates"}[`PositionHamiltonian.motion_coordinates`] · {bpref "lean:AOCM.PositionHamiltonian.motion_momentum_coordinate"}[`PositionHamiltonian.motion_momentum_coordinate`] · {bpref "lean:AOCM.PositionHamiltonian.existsUnique_global_motion"}[`PositionHamiltonian.existsUnique_global_motion`] · {bpref "lean:AOCM.PositionHamiltonian.complete"}[`PositionHamiltonian.complete`] · {bpref "lean:AOCM.PositionHamiltonian.momentum_hessian_zero"}[`PositionHamiltonian.momentum_hessian_zero`] · {bpref "lean:AOCM.PositionHamiltonian.velocityRule_not_injective"}[`PositionHamiltonian.velocityRule_not_injective`]
:::
::::

# Legendre correspondence
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "10.23" "Legendre map" "paper-10-23"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
Its _time-preserving Legendre map_ is


$$`\mathbb F L:D\to\mathbb R\times\mathcal P_Q,\qquad
\mathbb F L((t,(q,v_q))):=(t,(q,p_L((t,(q,v_q))))).`



:::aocm_links
[Paper, p. 69](/../output/pdf/aocm.pdf#page=69) · {bpref "lean:AOCM.Lagrangian.legendre"}[`Lagrangian.legendre`]
:::
::::

::::aocm_block "Proposition" "10.24" "Regularity: local Legendre invertibility" "paper-10-24"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`. Then


$$`L\text{ is regular}
\quad\Longleftrightarrow\quad
\mathbb F L\text{ is a local diffeomorphism at every }z\in D.`



:::aocm_links
[Paper, p. 69](/../output/pdf/aocm.pdf#page=69) · {bpref "lean:AOCM.Lagrangian.regular_iff_localLegendre"}[`Lagrangian.regular_iff_localLegendre`] · {bpref "lean:AOCM.Lagrangian.momentum_coordinate"}[`Lagrangian.momentum_coordinate`] · {bpref "lean:AOCM.Lagrangian.velocityHessian_coordinate"}[`Lagrangian.velocityHessian_coordinate`] · {bpref "lean:AOCM.Lagrangian.legendreCoordinates_bijective_iff"}[`Lagrangian.legendreCoordinates_bijective_iff`] · {bpref "lean:AOCM.Lagrangian.legendre_in_coordinates"}[`Lagrangian.legendre_in_coordinates`] · {bpref "lean:AOCM.localDiffeomorph_of_bijective_fderiv"}[`localDiffeomorph_of_bijective_fderiv`] · {bpref "lean:AOCM.localDiffeomorphAt_chart_iff"}[`localDiffeomorphAt_chart_iff`]
:::
::::

:::aocm_proof
Choose a configuration chart $`\varphi` and write
$`L_\varphi:=L\circ\widehat\varphi^{-1}`. In its induced tangent and
cotangent coordinates, the map is


$$`(t,(x,u))\longmapsto
\bigl(t,\bigl(x,L_{\varphi,u}((t,(x,u)))\bigr)\bigr).`


Its derivative is block triangular, with diagonal blocks
$`1`, $`I_{\dim Q}`, and $`L_{\varphi,uu}`.
It is invertible exactly when the velocity Hessian is invertible.
The inverse function theorem proves the forward implication; the
chain rule applied to any smooth local inverse proves the converse.
:::

::::aocm_block "Definition" "10.25" "Hyperregular Lagrangian" "paper-10-25"
Let $`Q` be a configuration manifold and
$`L\in C^\infty(\mathbb R\times TQ,\mathbb R)`.
The Lagrangian $`L` is _hyperregular_ if and only if


$$`\mathbb F L:\mathbb R\times TQ\longrightarrow\mathbb R\times T^*Q
\quad\text{is a diffeomorphism}.`



:::aocm_links
[Paper, p. 69](/../output/pdf/aocm.pdf#page=69) · {bpref "lean:AOCM.Lagrangian.IsHyperregular"}[`Lagrangian.IsHyperregular`]
:::
::::

::::aocm_block "Example" "" "Regularity without global Legendre invertibility" "paper-10-ex2"
On $`Q=\mathbb R^2`, with $`D=\mathbb R\times T\mathbb R^2`, let
$`L((t,(x,u)))=e^{u^1}\cos u^2`.
The momentum components and Hessian determinant are


$$`p=(e^{u^1}\cos u^2,-e^{u^1}\sin u^2),\qquad
\det L_{uu}=-e^{2u^1}\ne0.`


Thus $`L` is regular. Velocities with second components differing
by $`2\pi` have the same momentum, and zero momentum is never attained.
The Legendre map is therefore neither injective nor surjective, so
$`L` is not hyperregular.

:::aocm_links
[Paper, p. 69](/../output/pdf/aocm.pdf#page=69) · {bpref "lean:AOCM.VariationalExamples.regular_not_hyperregular"}[`VariationalExamples.regular_not_hyperregular`] · {bpref "lean:AOCM.VariationalExamples.expCosLagrangian_det"}[`VariationalExamples.expCosLagrangian_det`] · {bpref "lean:AOCM.VariationalExamples.expCosLagrangian_regular"}[`VariationalExamples.expCosLagrangian_regular`] · {bpref "lean:AOCM.VariationalExamples.expCosLagrangian_momentum_ne_zero"}[`VariationalExamples.expCosLagrangian_momentum_ne_zero`] · {bpref "lean:AOCM.VariationalExamples.expCosLagrangian_periodic"}[`VariationalExamples.expCosLagrangian_periodic`] · {bpref "lean:AOCM.VariationalExamples.expCosLagrangian_not_injective"}[`VariationalExamples.expCosLagrangian_not_injective`] · {bpref "lean:AOCM.VariationalExamples.expCosLagrangian_not_hyperregular"}[`VariationalExamples.expCosLagrangian_not_hyperregular`]
:::
::::

::::aocm_block "Definition" "10.26" "Legendre Hamiltonian" "paper-10-26"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
Let $`V\subseteq D` and $`\Omega\subseteq\mathbb R\times\mathcal P_Q`
be nonempty open sets such that
$`\Phi:=\mathbb F L|_V:V\to\Omega` is a diffeomorphism.
The _Legendre Hamiltonian on the branch $`V`_ is


$$`H_{L,V}:\Omega\to\mathbb R,\qquad H_{L,V}:=(E_L|_V)\circ\Phi^{-1}.`



:::aocm_links
[Paper, p. 69](/../output/pdf/aocm.pdf#page=69) · {bpref "lean:AOCM.Lagrangian.Branch.hamiltonian"}[`Lagrangian.Branch.hamiltonian`]
:::
::::

::::aocm_block "Theorem" "10.27" "Lagrangian–Hamiltonian correspondence (regular branch)" "paper-10-27"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
Let $`V\subseteq D` and $`\Omega\subseteq\mathbb R\times\mathcal P_Q`
be nonempty open sets such that
$`\Phi:=\mathbb F L|_V:V\to\Omega` is a diffeomorphism.
Put


$$`\mathcal M_{L,V}:=(Q,V,L|_V),\qquad
\mathcal M_H:=(Q,\Omega,H_{L,V}).`


Let $`I\subseteq\mathbb R` be a nonempty open interval.
For every $`\gamma\in\operatorname{Adm}_V(I)`, define


$$`\sigma_\gamma(t):=
 (\gamma(t),p_{L}(\ell_\gamma(t)))\in T^*Q.`


The map


$$`\operatorname{Mot}_{\mathcal M_{L,V}}(I)
\longrightarrow\operatorname{Mot}_{\mathcal M_H}(I),\qquad
\gamma\longmapsto\sigma_\gamma`


is a bijection with inverse $`\sigma\mapsto\rho_Q\circ\sigma`.

:::aocm_links
[Paper, p. 70](/../output/pdf/aocm.pdf#page=70) · {bpref "lean:AOCM.Lagrangian.Branch.stationary_iff_hamiltonian"}[`Lagrangian.Branch.stationary_iff_hamiltonian`] · {bpref "lean:AOCM.Lagrangian.Branch.reconstruct_unique"}[`Lagrangian.Branch.reconstruct_unique`] · {bpref "lean:AOCM.Lagrangian.Branch.history_bijection"}[`Lagrangian.Branch.history_bijection`] · {bpref "lean:AOCM.Lagrangian.Branch.nativeMotionEquiv_phaseLift"}[`Lagrangian.Branch.nativeMotionEquiv_phaseLift`] · {bpref "lean:AOCM.Lagrangian.Branch.nativeMotionEquiv_state"}[`Lagrangian.Branch.nativeMotionEquiv_state`]
:::
::::

:::aocm_proof
By Proposition [10.24](/chapter-10/#paper-10-24), the invertible branch
$`\Phi` makes $`L|_V` regular. The function
$`H_{L,V}=E_{L}|_V\circ\Phi^{-1}` is smooth,
so the stated mechanical models admit their evolution realizations.

Put $`H:=H_{L,V}`, and choose a configuration chart
$`\varphi`. Write $`L_\varphi:=L\circ\widehat\varphi^{-1}` and
$`H_\varphi((t,(x,p))):=
H((t,\varphi_{\mathrm{cot}}^{-1}((x,p))))`
on their respective coordinate domains. Write the inverse branch as
$`\lambda((t,(x,p)))=(t,(x,b((t,(x,p)))))`.
As functions on this coordinate domain,
$`H_\varphi=\sum_i p_i b^i-L_\varphi\circ\lambda` and
$`p_i=L_{\varphi,u^i}\circ\lambda`.
Differentiation therefore cancels every $`db^i` term and gives


$$`\frac{\partial H_\varphi}{\partial p_i}=b^i,\qquad
\frac{\partial H_\varphi}{\partial x^i}
 =-L_{\varphi,x^i}\circ\lambda,\qquad
\partial_t H_\varphi=-(\partial_t L_\varphi)\circ\lambda.`


Along histories below, the derivatives of $`L_\varphi` are evaluated
on the inverse branch.
A stationary history, with phase coordinates $`(\xi,\varpi)`, satisfies
$`\dot\varpi_i=L_{\varphi,x^i}` and
$`\dot\xi^i(t)=b^i((t,(\xi(t),\varpi(t))))`, which are Hamilton's equations.
Conversely, a Hamiltonian motion is smooth by its smooth ODE;
$`\dot\xi^i=H_{\varphi,p_i}=b^i` makes its inverse Legendre image
the time–state history of $`\rho_Q\circ\sigma`.
The second Hamilton equation then gives the Euler–Lagrange equations.
The momentum identity and $`\rho_Q\circ\sigma_\gamma=\gamma`
show that the two constructions are inverse.
:::

::::aocm_block "Proposition" "10.28" "Legendre correspondence: evolution fields" "paper-10-28"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
Let $`V\subseteq D` and $`\Omega\subseteq\mathbb R\times\mathcal P_Q`
be nonempty open sets such that
$`\Phi:=\mathbb F L|_V:V\to\Omega` is a diffeomorphism.
Then


$$`T_z\Phi[\Gamma_{L|_V}(z)]
 =\widehat X_{H_{L,V}}(\Phi(z))
\qquad(z\in V).`



:::aocm_links
[Paper, p. 70](/../output/pdf/aocm.pdf#page=70) · {bpref "lean:AOCM.Lagrangian.Branch.evolutionField_conjugacy"}[`Lagrangian.Branch.evolutionField_conjugacy`]
:::
::::

:::aocm_proof
The branch makes $`L|_V` regular by
Proposition [10.24](/chapter-10/#paper-10-24). Choose a local Lagrangian motion
through $`z`, using its evolution realization. Theorem [10.27](/chapter-10/#paper-10-27)
sends it to a Hamiltonian motion. Their lifted histories satisfy
$`\eta_{\sigma_\gamma}=\Phi\circ\ell_\gamma`.
Differentiate this identity at $`z`.
:::

::::aocm_block "Proposition" "10.29" "Legendre correspondence: preservation of maximality" "paper-10-29"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
Let $`V\subseteq D` and $`\Omega\subseteq\mathbb R\times\mathcal P_Q`
be nonempty open sets such that
$`\Phi:=\mathbb F L|_V:V\to\Omega` is a diffeomorphism.
Put $`\mathcal M_{L,V}:=(Q,V,L|_V)`,
$`\mathcal M_H:=(Q,\Omega,H_{L,V})`, and let
$`\gamma\in\operatorname{Mot}_{\mathcal M_{L,V}}(I)`.
Define $`\sigma_\gamma(t):=(\gamma(t),p_{L}(\ell_\gamma(t)))`.
Then


$$`\begin{aligned}
&\nexists\,J\supsetneq I,\ \widetilde\gamma\in\operatorname{Mot}_{\mathcal M_{L,V}}(J),
\quad\widetilde\gamma|_I=\gamma\\
&\quad\Longleftrightarrow\quad
\nexists\,J\supsetneq I,\ \widetilde\sigma\in\operatorname{Mot}_{\mathcal M_H}(J),
\quad\widetilde\sigma|_I=\sigma_\gamma,
\end{aligned}`


where $`J\subseteq\mathbb R` ranges over nonempty open intervals.

:::aocm_links
[Paper, p. 71](/../output/pdf/aocm.pdf#page=71) · {bpref "lean:AOCM.Lagrangian.Branch.modelMotionEquiv_isMaximal_iff"}[`Lagrangian.Branch.modelMotionEquiv_isMaximal_iff`] · {bpref "lean:AOCM.Lagrangian.Branch.modelMotionEquiv_extends_iff"}[`Lagrangian.Branch.modelMotionEquiv_extends_iff`] · {bpref "lean:AOCM.Lagrangian.Branch.modelMotionEquiv_restrict"}[`Lagrangian.Branch.modelMotionEquiv_restrict`]
:::
::::

:::aocm_proof
The lift and inverse in Theorem [10.27](/chapter-10/#paper-10-27)
commute with restriction, and hence preserve proper extensions.
:::

:::aocm_block "Remark" "" "" ""
For regular $`L`, each state has a local inverse Legendre branch;
regularity alone does not guarantee a single inverse branch on an
open neighborhood of $`(\mathbb F L\circ\ell_\gamma)(I)` for an
entire admissible history $`\gamma\in\operatorname{Adm}_D(I)`.
Hyperregularity supplies the global branch $`V=\mathbb R\times TQ`.
Hyperregularity does not imply existence of motion for all time.
The geometric correspondence and its time-dependent form are standard
([Marsden and Ratiu 1999](/references/#cite-marsden1999introduction), Theorem 7.4.3 and Exercise 7.1-1).
:::

::::aocm_block "Theorem" "10.30" "Newtonian–Lagrangian–Hamiltonian correspondence" "paper-10-30"
Let $`Q` be a configuration manifold and $`g` a mass metric on $`Q`, $`B\subseteq\mathbb R\times Q` nonempty and open,
and $`U\in C^\infty(B,\mathbb R)`. Set


$$`\begin{aligned}
D_B&:=\{(t,(q,v_q))\in\mathbb R\times TQ:(t,q)\in B\},\\
\Omega_B&:=\{(t,(q,p_q))\in\mathbb R\times T^*Q:(t,q)\in B\}.
\end{aligned}`


Let $`L=L_{g,U}` on $`D_B` and
$`F((t,(q,v_q))):=-d_QU((t,q))`.
Define $`H\in C^\infty(\Omega_B,\mathbb R)` by


$$`H((t,(q,p_q)))
 =\tfrac12p_q[g_q^\sharp(p_q)]+U((t,q)).`


Let


$$`\mathcal M_F:=(Q,D_B,g,\nabla^g,F),\qquad
\mathcal M_L:=(Q,D_B,L),\qquad
\mathcal M_H:=(Q,\Omega_B,H)`


be the resulting Newtonian, Lagrangian, and cotangent Hamiltonian models.
For every nonempty open interval $`I\subseteq\mathbb R`,


$$`\operatorname{Mot}_{\mathcal M_F}(I)=\operatorname{Mot}_{\mathcal M_L}(I),
\qquad
\operatorname{Mot}_{\mathcal M_L}(I)\xrightarrow{\ \sim\ }
\operatorname{Mot}_{\mathcal M_H}(I),
\quad\gamma\mapsto
\bigl[t\mapsto(\gamma(t),g_{\gamma(t)}^\flat(\dot\gamma(t)))\bigr].`


The latter inverse is $`\sigma\mapsto\rho_Q\circ\sigma`.

:::aocm_links
[Paper, p. 71](/../output/pdf/aocm.pdf#page=71) · {bpref "lean:AOCM.MassMetric.naturalHamiltonianOn_apply"}[`MassMetric.naturalHamiltonianOn_apply`] · {bpref "lean:AOCM.MassMetric.three_formulationsOn"}[`MassMetric.three_formulationsOn`] · {bpref "lean:AOCM.MassMetric.natural_reconstructOn"}[`MassMetric.natural_reconstructOn`] · {bpref "lean:AOCM.MassMetric.naturalBranchOn_restrictedLagrangian"}[`MassMetric.naturalBranchOn_restrictedLagrangian`] · {bpref "lean:AOCM.MassMetric.naturalBranchOn_hamiltonian"}[`MassMetric.naturalBranchOn_hamiltonian`] · {bpref "lean:AOCM.MassMetric.naturalBranchOn_phaseLift"}[`MassMetric.naturalBranchOn_phaseLift`] · {bpref "lean:AOCM.Lagrangian.Branch.history_bijection"}[`Lagrangian.Branch.history_bijection`]
:::
::::

:::aocm_proof
Fiber differentiation gives $`p_{L}((t,(q,v_q)))=g_q^\flat(v_q)`.
The smooth inverse is
$`(t,(q,p_q))\mapsto(t,(q,g_q^\sharp(p_q)))`.
Both maps preserve $`(t,q)`, so they restrict to inverse maps between
the specified open domains. They give the formula for $`H`.
Apply Theorems [9.20](/chapter-9/#paper-9-20)
and [10.27](/chapter-10/#paper-10-27).
:::

::::aocm_block "Proposition" "10.31" "Energy identification for natural systems" "paper-10-31"
Let $`Q` be a configuration manifold and $`g` a mass metric on $`Q`, $`B\subseteq\mathbb R\times Q`
nonempty and open, and $`U\in C^\infty(B,\mathbb R)`. Set


$$`\begin{aligned}
D_B&:=\{(t,(q,v_q)):(t,q)\in B,\ v_q\in T_qQ\},\\
\Omega_B&:=\{(t,(q,p_q)):(t,q)\in B,\ p_q\in T_q^*Q\},\\
L&:=L_{g,U},\qquad
H((t,(q,p_q))):=\tfrac12p_q[g_q^\sharp(p_q)]+U((t,q)),\\
E((t,(q,v_q)))&:=\tfrac12g_q(v_q,v_q)+U((t,q)).
\end{aligned}`


Then, on $`D_B`,


$$`H\circ\mathbb F L=E_{L}=E.`



:::aocm_links
[Paper, p. 72](/../output/pdf/aocm.pdf#page=72) · {bpref "lean:AOCM.MassMetric.naturalHamiltonianOn_legendre_energy"}[`MassMetric.naturalHamiltonianOn_legendre_energy`] · {bpref "lean:AOCM.MassMetric.naturalOn_energy"}[`MassMetric.naturalOn_energy`]
:::
::::

:::aocm_proof
Definition [10.26](/chapter-10/#paper-10-26) gives
$`H\circ\mathbb F L=E_{L}`.
Proposition [9.26](/chapter-9/#paper-9-26) gives
$`E_{L}((t,(q,v_q)))=K_g((t,(q,v_q)))+U((t,q))=E((t,(q,v_q)))`.
:::

::::aocm_block "Example" "" "Caldirola–Kanai Hamiltonian" "paper-10-ex3"
Let $`m,k,\beta>0`, $`Q=\mathbb R`, and


$$`L((t,(x,u))):=e^{\beta t}
 \bigl(\tfrac12mu^2-\tfrac12kx^2\bigr).`


Its momentum component is $`p=me^{\beta t}u`. The inverse is
$`u=e^{-\beta t}p/m`, so on $`\Omega=\mathbb R\times T^*\mathbb R` the Hamiltonian is


$$`H((t,(x,p)))
 =\frac{e^{-\beta t}p^2}{2m}+\frac{k e^{\beta t}x^2}{2}.`


Hamilton's equations are
$`\dot\xi=e^{-\beta t}\varpi/m` and
$`\dot\varpi=-ke^{\beta t}\xi`. Differentiating the first and
substituting the second gives
$`m\ddot\xi+m\beta\dot\xi+k\xi=0`.
This is Kanai's classical Hamiltonian with $`\alpha=\beta` and
$`\omega^2=k/m` ([Kanai 1948](/references/#cite-kanai1948), pp. 440–441).

:::aocm_links
[Paper, p. 72](/../output/pdf/aocm.pdf#page=72) · {bpref "lean:AOCM.VariationalExamples.caldirola_kanai"}[`VariationalExamples.caldirola_kanai`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_apply"}[`VariationalExamples.CaldirolaKanai.hamiltonian_apply`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_legendre_energy"}[`VariationalExamples.CaldirolaKanai.hamiltonian_legendre_energy`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.hamiltonian_motion"}[`VariationalExamples.CaldirolaKanai.hamiltonian_motion`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.inverseState_legendre"}[`VariationalExamples.CaldirolaKanai.inverseState_legendre`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.legendre_inverseState"}[`VariationalExamples.CaldirolaKanai.legendre_inverseState`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.hyperregular"}[`VariationalExamples.CaldirolaKanai.hyperregular`]
:::
::::

# Poisson brackets and observables
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "10.32" "Poisson bracket (canonical form)" "paper-10-32"
Let $`Q` be a configuration manifold, let $`O\subseteq\mathcal P_Q`
be open, and let
$`f,h\in C^\infty(O,\mathbb R)`.
Their _canonical Poisson bracket_ is


$$`\{f,h\}:O\to\mathbb R,\qquad
\{f,h\}(\zeta):=df_\zeta[X_h(\zeta)].`



:::aocm_links
[Paper, p. 72](/../output/pdf/aocm.pdf#page=72) · {bpref "lean:AOCM.Canonical.bracket"}[`Canonical.bracket`] · {bpref "lean:AOCM.Canonical.bracket_regular"}[`Canonical.bracket_regular`]
:::
::::

::::aocm_block "Proposition" "10.33" "Poisson algebra of observables" "paper-10-33"
Let $`Q` be a configuration manifold and $`O\subseteq\mathcal P_Q`
open. The bracket on
$`C^\infty(O,\mathbb R)` of Definition [10.32](/chapter-10/#paper-10-32) is bilinear, antisymmetric,
and satisfies the product rule and Jacobi identity:


$$`\{fg,h\}=f\{g,h\}+g\{f,h\},\qquad
\{f,\{g,h\}\}+\{g,\{h,f\}\}+\{h,\{f,g\}\}=0.`


Here $`f,g,h\in C^\infty(O,\mathbb R)` are arbitrary.

:::aocm_links
[Paper, p. 73](/../output/pdf/aocm.pdf#page=73) · {bpref "lean:AOCM.Canonical.bracket_algebra"}[`Canonical.bracket_algebra`] · {bpref "lean:AOCM.Canonical.bracket_jacobi"}[`Canonical.bracket_jacobi`] · {bpref "lean:AOCM.Canonical.bracket_coordinates"}[`Canonical.bracket_coordinates`] · {bpref "lean:AOCM.Canonical.field_add"}[`Canonical.field_add`] · {bpref "lean:AOCM.Canonical.field_smul"}[`Canonical.field_smul`] · {bpref "lean:AOCM.Canonical.bracketValue_antisymm"}[`Canonical.bracketValue_antisymm`] · {bpref "lean:AOCM.Canonical.observableInChart_fderiv"}[`Canonical.observableInChart_fderiv`] · {bpref "lean:AOCM.Canonical.bracket_inChart"}[`Canonical.bracket_inChart`] · {bpref "lean:AOCM.Canonical.field_coordinates"}[`Canonical.field_coordinates`] · {bpref "lean:AOCM.constantBracket_jacobi"}[`constantBracket_jacobi`] · {bpref "lean:AOCM.ConfigurationManifold.phasePoissonMap_skew"}[`ConfigurationManifold.phasePoissonMap_skew`] · {bpref "lean:AOCM.Canonical.observableInChart_contDiffAt"}[`Canonical.observableInChart_contDiffAt`] · {bpref "lean:AOCM.Canonical.bracket_constantInChart"}[`Canonical.bracket_constantInChart`] · {bpref "lean:AOCM.Canonical.observableInChart_bracket_eventuallyEq"}[`Canonical.observableInChart_bracket_eventuallyEq`]
:::
::::

:::aocm_proof
Proposition [10.22](/chapter-10/#paper-10-22) gives, in cotangent coordinates,


$$`\{f,h\}=\sum_i(f_{x^i}h_{p_i}-f_{p_i}h_{x^i}).`


This proves bilinearity,
antisymmetry and the product rule. To check Jacobi, write it as
$`\{f,h\}=\sum_{a,b}\mathbb J^{ab}f_a h_b`, where $`n:=\dim Q` and
$`\mathbb J=\left(\begin{smallmatrix}0&I_n\\-I_n&0\end{smallmatrix}\right)`
is constant. After expanding the cyclic sum, terms containing second
derivatives of each one of $`f,g,h` cancel in pairs by
$`\mathbb J^{ab}=-\mathbb J^{ba}` and equality of mixed partial derivatives.
No derivatives of $`\mathbb J` occur. The identity therefore holds in every
cotangent chart, hence globally.
:::

::::aocm_block "Proposition" "10.34" "Hamiltonian evolution of observables" "paper-10-34"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian
model, let $`A\in C^\infty(\Omega,\mathbb R)`, and let
$`\sigma\in\operatorname{Mot}_{\mathcal M_H}(I)`.
Then, for every $`t\in I`,


$$`\frac{d}{dt}A((t,\sigma(t)))
 =\partial_tA((t,\sigma(t)))
   +\{A_t,H_t\}(\sigma(t)).`



:::aocm_links
[Paper, p. 73](/../output/pdf/aocm.pdf#page=73) · {bpref "lean:AOCM.Hamiltonian.observable_evolution"}[`Hamiltonian.observable_evolution`] · {bpref "lean:AOCM.Hamiltonian.phaseDifferential_apply"}[`Hamiltonian.phaseDifferential_apply`] · {bpref "lean:AOCM.Hamiltonian.timeDerivative_eq_mfderiv"}[`Hamiltonian.timeDerivative_eq_mfderiv`]
:::
::::

:::aocm_proof
At each $`t`, apply the chain rule and substitute
$`\dot\sigma(t)=X_{H_t}(\sigma(t))`.
The phase derivative is the bracket by its definition.
:::

::::aocm_block "Proposition" "10.35" "Hamiltonian-energy balance" "paper-10-35"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian
model and $`\sigma\in\operatorname{Mot}_{\mathcal M_H}(I)`.
Then, for every $`t\in I`,


$$`\frac{d}{dt}H((t,\sigma(t)))
 =\partial_t H((t,\sigma(t))).`



:::aocm_links
[Paper, p. 73](/../output/pdf/aocm.pdf#page=73) · {bpref "lean:AOCM.Hamiltonian.energy_balance"}[`Hamiltonian.energy_balance`]
:::
::::

:::aocm_proof
Apply Proposition [10.34](/chapter-10/#paper-10-34) with $`A=H`.
Antisymmetry gives $`\{H_t,H_t\}=0`.
:::

::::aocm_block "Theorem" "10.36" "Conservation of an autonomous Hamiltonian" "paper-10-36"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian
model with $`\partial_t H=0`, and let
$`\sigma\in\operatorname{Mot}_{\mathcal M_H}(I)`. Then


$$`\forall s,t\in I,\qquad
H((s,\sigma(s)))=H((t,\sigma(t))).`



:::aocm_links
[Paper, p. 73](/../output/pdf/aocm.pdf#page=73) · {bpref "lean:AOCM.Hamiltonian.energy_constant"}[`Hamiltonian.energy_constant`]
:::
::::

:::aocm_proof
Proposition [10.35](/chapter-10/#paper-10-35) gives zero derivative on the interval $`I`.
:::

:::aocm_block "Remark" "" "" ""
The Poisson bracket expresses the rate of change caused by the
Hamiltonian field; the separate $`\partial_tA` term records explicit
time dependence of the observable
([Tong ](/references/#cite-tongdynamics), Sections 4.1 and 4.3).
:::

:::aocm_block "Remark" "" "" ""
Conservation of the Hamiltonian and identification with mechanical
energy are different statements. Proposition [10.31](/chapter-10/#paper-10-31)
supplies the additional energy identification; the
[damped example](/chapter-9/#paper-9-ex2) shows its limitation.
:::

# Time-independent canonical transformations
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "10.37" "Canonical transformation (time-independent)" "paper-10-37"
Let $`Q` be a configuration manifold and
$`O,O'\subseteq\mathcal P_Q` nonempty and open.
A diffeomorphism $`\Psi:O\to O'` is called a
_canonical transformation_ if and only if


$$`\Psi^*(\omega_Q|_{O'})=\omega_Q|_O.`



:::aocm_links
[Paper, p. 74](/../output/pdf/aocm.pdf#page=74) · {bpref "lean:AOCM.CanonicalTransformation"}[`CanonicalTransformation`]
:::
::::

::::aocm_block "Proposition" "10.38" "Canonical covariance of Hamiltonian dynamics" "paper-10-38"
Let $`Q` be a configuration manifold, $`O,O'\subseteq\mathcal P_Q`
nonempty and open, and $`\Psi:O\to O'` a canonical transformation.
Let $`J\subseteq\mathbb R` be a nonempty open interval and
$`H\in C^\infty(J\times O,\mathbb R)`. Define $`H':J\times O'\to\mathbb R` by


$$`H'((t,\zeta')):=H((t,\Psi^{-1}(\zeta'))),`


and put


$$`\mathcal M_H:=(Q,J\times O,H),\quad
\mathcal M_H':=(Q,J\times O',H').`


For every nonempty open interval $`I\subseteq J`,


$$`\operatorname{Mot}_{\mathcal M_H}(I)
\xrightarrow{\ \sim\ }\operatorname{Mot}_{\mathcal M_H'}(I),
\qquad\sigma\longmapsto\Psi\circ\sigma,`


with inverse $`\sigma'\mapsto\Psi^{-1}\circ\sigma'`.

:::aocm_links
[Paper, p. 74](/../output/pdf/aocm.pdf#page=74) · {bpref "lean:AOCM.CanonicalTransformation.covariance"}[`CanonicalTransformation.covariance`] · {bpref "lean:AOCM.CanonicalTransformation.transformed_covariance"}[`CanonicalTransformation.transformed_covariance`] · {bpref "lean:AOCM.CanonicalTransformation.extend_mfderiv"}[`CanonicalTransformation.extend_mfderiv`] · {bpref "lean:AOCM.CanonicalTransformation.mapState_contMDiff"}[`CanonicalTransformation.mapState_contMDiff`] · {bpref "lean:AOCM.CanonicalTransformation.phaseDifferential_mapState"}[`CanonicalTransformation.phaseDifferential_mapState`] · {bpref "lean:AOCM.CanonicalTransformation.field_mapState"}[`CanonicalTransformation.field_mapState`] · {bpref "lean:AOCM.CanonicalTransformation.mapHistory_isMotion"}[`CanonicalTransformation.mapHistory_isMotion`] · {bpref "lean:AOCM.CanonicalTransformation.transformed_regular"}[`CanonicalTransformation.transformed_regular`]
:::
::::

:::aocm_proof
At $`\zeta\in O`, preservation of $`\omega_Q` gives, for every
$`W\in T_\zeta O`,


$$`\begin{aligned}
(\omega_Q)_{\Psi(\zeta)}
 (T_\zeta\Psi[X_{H_t}(\zeta)],T_\zeta\Psi[W])
 &=d(H_t)_\zeta[W]\\
 &=d(H'_t)_{\Psi(\zeta)}[T_\zeta\Psi[W]].
\end{aligned}`


Surjectivity of $`T_\zeta\Psi` and nondegeneracy of $`\omega_Q`
identify the pushed-forward field with $`X_{H'_t}`.
The chain rule and the same argument for $`\Psi^{-1}` give the
claimed inverse correspondence of histories.
:::

::::aocm_block "Example" "" "Canonical momentum shift" "paper-10-ex4"
Let $`Q` be a configuration manifold, let $`\chi\in C^\infty(Q,\mathbb R)`, and define
$`\Psi((q,p_q)):=(q,p_q+d\chi_q)`.
Its inverse subtracts $`d\chi_q`, and


$$`\Psi^*\theta_Q=\theta_Q+\rho_Q^*(d\chi),\qquad
\Psi^*\omega_Q=\omega_Q.`


The first identity follows by evaluating both sides on a tangent
vector and using $`\rho_Q\circ\Psi=\rho_Q`; exterior differentiation
and $`d^2\chi=0` give the second. Thus $`\Psi` is canonical.
It realizes the momentum change in
Proposition [9.28](/chapter-9/#paper-9-28) when $`\chi` is time independent;
see ([Marsden and Ratiu 1999](/references/#cite-marsden1999introduction), Section 6.6).

:::aocm_links
[Paper, p. 74](/../output/pdf/aocm.pdf#page=74) · {bpref "lean:AOCM.MomentumShift.inverse_shift"}[`MomentumShift.inverse_shift`] · {bpref "lean:AOCM.MomentumShift.shift_inverse"}[`MomentumShift.shift_inverse`] · {bpref "lean:AOCM.MomentumShift.canonical"}[`MomentumShift.canonical`] · {bpref "lean:AOCM.MomentumShift.shift_contMDiff"}[`MomentumShift.shift_contMDiff`] · {bpref "lean:AOCM.MomentumShift.inverse_eq_shift_neg"}[`MomentumShift.inverse_eq_shift_neg`] · {bpref "lean:AOCM.MomentumShift.liouville_shift"}[`MomentumShift.liouville_shift`] · {bpref "lean:AOCM.MomentumShift.shiftInChart_fderiv"}[`MomentumShift.shiftInChart_fderiv`] · {bpref "lean:AOCM.MomentumShift.shift_derivative_inChart"}[`MomentumShift.shift_derivative_inChart`] · {bpref "lean:AOCM.MomentumShift.form_shift"}[`MomentumShift.form_shift`]
:::
::::

:::aocm_block "Remark" "" "" ""
Canonical covariance transforms the Hamiltonian along with the phase
coordinates. It is a symmetry of a fixed Hamiltonian only when that
Hamiltonian is also preserved.
Proposition [10.38](/chapter-10/#paper-10-38) fixes $`\Psi` in time.
A time-dependent transformation adds a transport term and is not
covered by replacing $`\Psi` with $`\Psi_t` in its formula.
:::

# Symplecticity and phase-volume preservation
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Remark" "" "" ""
Smooth ODE theory supplies smooth local evolutions near every admitted
initial phase state of a smooth Hamiltonian model
([Teschl 2012](/references/#cite-teschl2012ode)). The preservation results below concern these smooth local
Hamiltonian evolutions.
:::

::::aocm_block "Definition" "10.39" "Local Hamiltonian evolution" "paper-10-39"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model,
$`J\subseteq\mathbb R` a nonempty open interval, $`s\in J`, and
$`O\subseteq\Omega_s` open. A smooth map
$`\Phi:J\times O\to\mathcal P_Q` is a
_local Hamiltonian evolution of $`\mathcal M_H` from time $`s`_
if and only if


$$`\forall\zeta\in O,\qquad
\Phi((s,\zeta))=\zeta,\qquad
[t\mapsto\Phi((t,\zeta))]\in\operatorname{Mot}_{\mathcal M_H}(J).`


Write $`\Phi_{t,s}(\zeta):=\Phi((t,\zeta))`.

:::aocm_links
[Paper, p. 75](/../output/pdf/aocm.pdf#page=75) · {bpref "lean:AOCM.Hamiltonian.LocalEvolution"}[`Hamiltonian.LocalEvolution`]
:::
::::

:::aocm_block "Notation" "" "Contraction and Lie differentiation" "not-form-differentiation"
For a smooth vector field $`X`, contraction inserts $`X` in the
first slot: $`(\iota_X\omega)(Y)=\omega(X,Y)`.
Write $`\mathcal L_X` for Lie differentiation of forms.
:::

::::aocm_block "Theorem" "10.40" "Symplecticity of Hamiltonian evolution" "paper-10-40"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model,
and let $`\Phi:J\times O\to\mathcal P_Q` be a local Hamiltonian evolution
of $`\mathcal M_H` from time $`s`. Then


$$`\Phi_{t,s}^*\omega_Q=\omega_Q|_O\qquad(t\in J).`



:::aocm_links
[Paper, p. 75](/../output/pdf/aocm.pdf#page=75) · {bpref "lean:AOCM.Hamiltonian.LocalEvolution.symplectic"}[`Hamiltonian.LocalEvolution.symplectic`] · {bpref "lean:AOCM.alternating_pullback_rate_zero"}[`alternating_pullback_rate_zero`] · {bpref "lean:AOCM.Hamiltonian.LocalEvolution.inParameters_time"}[`Hamiltonian.LocalEvolution.inParameters_time`] · {bpref "lean:AOCM.Hamiltonian.LocalEvolution.hamiltonian_pairing"}[`Hamiltonian.LocalEvolution.hamiltonian_pairing`] · {bpref "lean:AOCM.Hamiltonian.LocalEvolution.inChart_pairing_rate_zero"}[`Hamiltonian.LocalEvolution.inChart_pairing_rate_zero`] · {bpref "lean:AOCM.Hamiltonian.LocalEvolution.pullback_initial"}[`Hamiltonian.LocalEvolution.pullback_initial`] · {bpref "lean:AOCM.Hamiltonian.LocalEvolution.pullback_regular_rate"}[`Hamiltonian.LocalEvolution.pullback_regular_rate`]
:::
::::

:::aocm_proof
Cartan's formula ([Cannas da Silva 2001](/references/#cite-cannas2006symplectic), Section 6.1) and the
defining Hamiltonian identity give


$$`\mathcal L_{X_{H_t}}\omega_Q
 =d(\iota_{X_{H_t}}\omega_Q)
   +\iota_{X_{H_t}}d\omega_Q
 =d(d H_t)=0.`


Differentiating a pullback along the evolution
([Cannas da Silva 2001](/references/#cite-cannas2006symplectic), Section 6.1) yields
$`\frac{d}{dt}\Phi_{t,s}^*\omega_Q
 =\Phi_{t,s}^*(\mathcal L_{X_{H_t}}\omega_Q)=0`.
At $`t=s`, the map is the identity on $`O`, proving the result.
:::

::::aocm_block "Theorem" "10.41" "Liouville's theorem: preservation of phase volume" "paper-10-41"
Let $`\mathcal M_H=(Q,\Omega,H)` be a cotangent Hamiltonian model,
set $`n:=\dim Q`, and give $`T^*Q` its symplectic volume form
$`\mu_Q:=\omega_Q^{\wedge n}/n!`.
For every local Hamiltonian evolution of $`\mathcal M_H`
$`\Phi:J\times O\to\mathcal P_Q` from time $`s`,


$$`\Phi_{t,s}^*\mu_Q=\mu_Q|_O\qquad(t\in J).`


For $`n=0`, the convention is $`\omega_Q^{\wedge0}=1`.

:::aocm_links
[Paper, p. 75](/../output/pdf/aocm.pdf#page=75) · {bpref "lean:AOCM.Hamiltonian.LocalEvolution.liouville"}[`Hamiltonian.LocalEvolution.liouville`]
:::
::::

:::aocm_proof
Pullback commutes with exterior products. Apply
Theorem [10.40](/chapter-10/#paper-10-40) to each factor of
$`\omega_Q^{\wedge n}`.
:::

:::aocm_block "Remark" "" "" ""
Symplectic and phase-volume preservation use the fixed symplectic form;
they do not require time independence of $`H`
([Cannas da Silva 2001](/references/#cite-cannas2006symplectic), Section 18.1)
([Tong ](/references/#cite-tongdynamics), Section 4.2).
These conclusions apply on intervals where the evolution exists and
do not assert completeness.
:::

# Linear damping in mechanical momentum coordinates
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "10.42" "Linear damping: obstruction for mechanical phase coordinates" "paper-10-42"
Let $`m,k,\beta>0`. On $`T^*\mathbb R` with coordinates $`(x,p)`,
identify $`p=mu` with mechanical momentum and set


$$`X=\frac{p}{m}\,\partial_x-(kx+\beta p)\,\partial_p.`


There is no smooth Hamiltonian $`H` on a nonempty open
$`\Omega\subseteq\mathbb R\times T^*\mathbb R` such that
$`X_{H_t}=X|_{\Omega_t}` for every $`t`, with the fixed
canonical form $`\omega_\mathbb R=dx\wedge dp`.

:::aocm_links
[Paper, p. 76](/../output/pdf/aocm.pdf#page=76) · {bpref "lean:AOCM.DampingObstruction.no_hamiltonian"}[`DampingObstruction.no_hamiltonian`] · {bpref "lean:AOCM.DampingObstruction.required_partials"}[`DampingObstruction.required_partials`] · {bpref "lean:AOCM.Cartesian.cotangentChart_apply"}[`Cartesian.cotangentChart_apply`] · {bpref "lean:AOCM.Cartesian.cotangentChart_symm_apply"}[`Cartesian.cotangentChart_symm_apply`]
:::
::::

:::aocm_proof
The field satisfies


$$`\iota_X\omega_\mathbb R=(kx+\beta p)\,dx+\frac{p}{m}\,dp,
\qquad d(\iota_X\omega_\mathbb R)=-\beta\,\omega_\mathbb R\ne0.`


For a Hamiltonian field the left-hand side is
$`d(d H_t)=0` on each nonempty time slice, a contradiction.
:::

:::aocm_block "Remark" "" "" ""
The obstruction fixes the identification of
phase momentum with mechanical momentum. The
[Caldirola–Kanai construction](/chapter-10/#paper-10-ex3) uses
$`p_{\rm can}=me^{\beta t}u` instead. At fixed time its phase area is
$`dx\wedge dp_{\rm can}=me^{\beta t}dx\wedge du`.
Contraction in position–velocity or mechanical-momentum coordinates
therefore does not prohibit this different Hamiltonian description.
:::
