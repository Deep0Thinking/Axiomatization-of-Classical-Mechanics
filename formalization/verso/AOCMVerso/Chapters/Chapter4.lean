import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "4. Newtonian Mechanics" =>
%%%
tag := "chapter-4"
file := "chapter-4"
htmlSplit := .never
number := false
%%%

# Mass metrics and reference connections
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "4.1" "Mass metric" "paper-4-1"
Let $`Q` be a configuration manifold.
A _mass metric on $`Q`_ is a smooth Riemannian metric on $`Q`.

:::aocm_links
[Paper, p. 23](/../output/pdf/aocm.pdf#page=23) · {bpref "lean:AOCM.MassMetric"}[`MassMetric`] · {bpref "lean:AOCM.MassMetric.flat_bijective"}[`MassMetric.flat_bijective`] · {bpref "lean:AOCM.MassMetric.sharp_flat"}[`MassMetric.sharp_flat`] · {bpref "lean:AOCM.MassMetric.flat_sharp"}[`MassMetric.flat_sharp`] · {bpref "lean:AOCM.MassMetric.sharp_smooth"}[`MassMetric.sharp_smooth`] · {bpref "lean:AOCM.MassMetric.sharp_force_contMDiff"}[`MassMetric.sharp_force_contMDiff`]
:::
::::

:::aocm_block "Remark" "" "" ""
The mass metric measures velocity with the system's inertial weights.
For a Cartesian particle, its quadratic form is the squared speed
multiplied by mass; for several particles these contributions add
([particle model](/chapter-7/#paper-7-1)). Half of this quantity
is kinetic energy. The metric plays the same role on other configuration
spaces. Lewis constructs such kinetic metrics from rigid-body mass data
([Lewis 2017](/references/#cite-lewis2017foundations), Sections 5.4 and 7.5).
Here a positive-definite, time-independent metric is supplied as data.
Its dependence on configuration can encode geometry even when all
particle masses are constant. Time-dependent or degenerate kinetic
forms, and kinetic energies not quadratic in velocity, require a
different model.
:::

:::aocm_block "Notation" "" "Metric maps" "prereq-metric-operations"
For a Riemannian metric $`g` on a smooth manifold $`Q`, write


$$`g_q^\flat:T_qQ\to T_q^*Q,\qquad
 g_q^\flat(v_q):=g_q(v_q,\cdot),\qquad
 g_q^\sharp:=(g_q^\flat)^{-1}.`


Its Levi–Civita connection is denoted by $`\nabla^g`
([Lee 2018](/references/#cite-lee2018riemannian), Chapter 5).
:::

::::aocm_block "Definition" "4.2" "Reference connection" "paper-4-2"
For a configuration manifold $`Q`, a smooth torsion-free affine
connection $`\nabla` on $`TQ` is called a
_reference connection on $`Q`_
([Lee 2018](/references/#cite-lee2018riemannian), Chapters 4 and 5).

:::aocm_links
[Paper, p. 23](/../output/pdf/aocm.pdf#page=23) · {bpref "lean:AOCM.ReferenceConnection"}[`ReferenceConnection`] · {bpref "lean:AOCM.ReferenceConnection.leibniz"}[`ReferenceConnection.leibniz`] · {bpref "lean:AOCM.ReferenceConnection.torsion_identity"}[`ReferenceConnection.torsion_identity`] · {bpref "lean:AOCM.ReferenceConnection.apply_smooth"}[`ReferenceConnection.apply_smooth`] · {bpref "lean:AOCM.ReferenceConnection.difference_symmetric"}[`ReferenceConnection.difference_symmetric`] · {bpref "lean:AOCM.ReferenceConnection.cov_contMDiffOn"}[`ReferenceConnection.cov_contMDiffOn`] · {bpref "lean:AOCM.ReferenceConnection.cov_eq_of_frame_firstJet"}[`ReferenceConnection.cov_eq_of_frame_firstJet`]
:::
::::

:::aocm_block "Notation" "" "Covariant differentiation along curves" "sec-connection-operations"
Let $`Q` be a smooth manifold and $`\nabla` a smooth affine
connection on $`Q`.
For a chart $`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^n`, write
$`\partial_{x^i}|_q:=(d\varphi_q)^{-1}(e_i)`, with
$`e_1,\ldots,e_n` the standard basis, and define its coefficients by


$$`\nabla_{\partial_{x^i}}\partial_{x^j}|_q
 =\sum_k C^k_{ij}(\varphi(q))\partial_{x^k}|_q.`


For $`\beta\in C^1(I,Q)`, a $`C^1` field $`W` along $`\beta`
is a family $`W(t)\in T_{\beta(t)}Q` whose associated map
$`t\mapsto(\beta(t),W(t))` is $`C^1`.
Write $`\mathcal D^\nabla_\beta W:=\nabla_{\dot\beta}W` for its
covariant derivative along $`\beta`
([Lee 2018](/references/#cite-lee2018riemannian), Chapter 4).
:::

::::aocm_block "Definition" "4.3" "Covariant acceleration of a history" "paper-4-3"
Let $`Q` be a configuration manifold, $`\nabla` a reference
connection on $`Q`, $`I\subseteq\mathbb R` a nonempty open interval,
and $`\gamma\in C^2(I,Q)`.
The _covariant acceleration of $`\gamma` relative to $`\nabla`_ is


$$`A_{\nabla,\gamma}(t):=(\mathcal D^\nabla_\gamma\dot\gamma)(t)
\in T_{\gamma(t)}Q,\qquad t\in I,`


where $`\mathcal D^\nabla_\gamma` is the covariant derivative along
$`\gamma`.

:::aocm_links
[Paper, p. 23](/../output/pdf/aocm.pdf#page=23) · {bpref "lean:AOCM.C1HistoryField"}[`C1HistoryField`] · {bpref "lean:AOCM.ReferenceConnection.along"}[`ReferenceConnection.along`] · {bpref "lean:AOCM.ReferenceConnection.along_eq_local"}[`ReferenceConnection.along_eq_local`] · {bpref "lean:AOCM.ReferenceConnection.along_continuous"}[`ReferenceConnection.along_continuous`] · {bpref "lean:AOCM.ConfigurationHistory.velocityField"}[`ConfigurationHistory.velocityField`] · {bpref "lean:AOCM.ReferenceConnection.acceleration"}[`ReferenceConnection.acceleration`]
:::
::::

:::aocm_block "Remark" "" "" ""
Velocities at different configurations belong to different tangent
spaces. A connection provides a rule for comparing them along a history.
Covariant acceleration measures the resulting change in velocity;
zero covariant acceleration specifies the reference free motion.
The choice of this rule is part of the mechanical description, rather
than something supplied by $`Q` alone. A connection on a configuration
manifold is not itself an inertial observer in physical space: it may
describe the reference motion of an entire constrained system.
The usual Riemannian formulation
uses the Levi–Civita connection $`\nabla^g` of the mass metric
([Muñoz-Lecanda 2021](/references/#cite-munozlecanda2021), Section 2.1).
We keep $`\nabla` independent of $`g` so that the role of metric
compatibility can be stated explicitly in Section [6](/chapter-6/).
:::

::::aocm_block "Proposition" "4.4" "Coordinate acceleration relative to a connection" "paper-4-4"
Let $`Q` be a configuration manifold, $`\nabla` a reference
connection on $`Q`, $`I\subseteq\mathbb R` a nonempty open interval,
and $`\gamma\in C^2(I,Q)`. Let
$`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^{\dim Q}` be a chart
with $`\gamma(I)\subseteq\mathcal U`, and let $`C^k_{ij}` be the
connection coefficients in that chart. Put $`\xi:=\varphi\circ\gamma`.
Then


$$`\bigl(d\varphi_{\gamma(t)}[A_{\nabla,\gamma}(t)]\bigr)^k
 =\ddot\xi^k(t)+\sum_{i,j}C^k_{ij}(\xi(t))\dot\xi^i(t)\dot\xi^j(t),
\qquad t\in I,\quad k=1,\ldots,\dim Q.`



:::aocm_links
[Paper, p. 24](/../output/pdf/aocm.pdf#page=24) · {bpref "lean:AOCM.ConfigurationChart.history_acceleration_components"}[`ConfigurationChart.history_acceleration_components`] · {bpref "lean:AOCM.ConfigurationChart.history_velocity_expansion"}[`ConfigurationChart.history_velocity_expansion`] · {bpref "lean:AOCM.ConfigurationChart.history_acceleration_expansion"}[`ConfigurationChart.history_acceleration_expansion`] · {bpref "lean:AOCM.ConfigurationChart.connectionCoefficient_smooth"}[`ConfigurationChart.connectionCoefficient_smooth`] · {bpref "lean:AOCM.IntervalCoordinates.velocity_component_derivative"}[`IntervalCoordinates.velocity_component_derivative`]
:::
::::

:::aocm_proof
Expand $`\dot\gamma=\sum_i\dot\xi^i\partial_{x^i}|_\gamma`
and use the connection product rule in
$`A_{\nabla,\gamma}=\mathcal D^\nabla_\gamma\dot\gamma`.
:::

::::aocm_block "Proposition" "4.5" "Continuity of covariant acceleration" "paper-4-5"
Let $`Q` be a configuration manifold, $`\nabla` a reference
connection on $`Q`, $`I\subseteq\mathbb R` a nonempty open interval,
and $`\gamma\in C^2(I,Q)`. Then


$$`\bigl[t\mapsto(\gamma(t),A_{\nabla,\gamma}(t))\bigr]
\in C^0(I,TQ).`



:::aocm_links
[Paper, p. 24](/../output/pdf/aocm.pdf#page=24) · {bpref "lean:AOCM.ReferenceConnection.acceleration_continuous"}[`ReferenceConnection.acceleration_continuous`]
:::
::::

:::aocm_proof
In each chart, Proposition [4.4](/chapter-4/#paper-4-4) expresses
the components through the continuous functions
$`\xi,\dot\xi,\ddot\xi` and the smooth coefficients $`C^k_{ij}`.
:::

# Force laws and force histories
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "4.6" "Generalized force law" "paper-4-6"
Let $`Q` be a configuration manifold and
$`D\subseteq\mathcal E_Q` an evolution domain.
The _generalized force laws on $`D`_ form


$$`\operatorname{Force}^1(D):=
\left\{(F(z))_{z\in D}:
\begin{array}{l}
F(z)\in T_{\pi_D(z)}^*Q\quad(z\in D),\\
\bigl[z\mapsto(\pi_D(z),F(z))\bigr]\in C^1(D,T^*Q)
\end{array}
\right\}.`



:::aocm_links
[Paper, p. 24](/../output/pdf/aocm.pdf#page=24) · {bpref "lean:AOCM.GeneralizedForceLaw"}[`GeneralizedForceLaw`] · {bpref "lean:AOCM.GeneralizedForceLaw.zero"}[`GeneralizedForceLaw.zero`] · {bpref "lean:AOCM.MassMetric.forceOfVector"}[`MassMetric.forceOfVector`]
:::
::::

:::aocm_block "Remark" "" "" ""
At $`z=(t,(q,v_q))\in D`, the value $`F(z)[w_q]` describes the virtual
work on a displacement $`w_q\in T_qQ`; linearity in $`w_q` gives
the covector type. Evaluation on $`v_q` gives power. Lewis develops
this pairing and uses time- and velocity-dependent force covectors
([Lewis 2017](/references/#cite-lewis2017foundations), Sections 6.4–6.5 and 8.3).
A Euclidean inner product represents a force covector by the familiar
force vector. The mass metric gives a different conversion:
$`g_q^\sharp F(z)` is the acceleration prescribed relative to
$`\nabla` by Proposition [4.15](/chapter-4/#paper-4-15).
:::

:::aocm_block "Remark" "" "" ""
As a family on $`D`, $`F` takes only time, configuration, and velocity
as state arguments. An equation containing acceleration on both sides
can still be second-order: the relevant question is whether it can
be resolved into one $`C^1` acceleration map on the chosen domain.
If the relation instead leaves several accelerations or only a
constraint, it does not yet specify such a law. A genuinely
higher-order equation or a dependence on unresolved history requires
additional data or a justified reduction.
Classical electromagnetic self-force expansions contain higher
derivatives ([Feynman et al. 1964](/references/#cite-feynman1964lectures), Section 28–4); treating them requires
additional analysis, not a universal prohibition on their occurrence.
:::

::::aocm_block "Definition" "4.7" "Force history" "paper-4-7"
Let $`Q` be a configuration manifold, $`I\subseteq\mathbb R` a nonempty
open interval, $`\gamma\in C^2(I,Q)`, and $`G=(G(t))_{t\in I}` a family
with $`G(t)\in T_{\gamma(t)}^*Q`.
The family $`G` is called a _force history along $`\gamma`_
if and only if


$$`\bigl[t\mapsto(\gamma(t),G(t))\bigr]\in C^0(I,T^*Q).`



:::aocm_links
[Paper, p. 25](/../output/pdf/aocm.pdf#page=25) · {bpref "lean:AOCM.ForceHistory"}[`ForceHistory`] · {bpref "lean:AOCM.GeneralizedForceLaw.alongHistory"}[`GeneralizedForceLaw.alongHistory`] · {bpref "lean:AOCM.GeneralizedForceLaw.alongHistory_contMDiff"}[`GeneralizedForceLaw.alongHistory_contMDiff`]
:::
::::

# Newtonian formulation
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "4.8" "Newtonian principle: Newton's second law (covariant form)" "paper-4-8"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an
evolution domain, $`g` a mass metric on $`Q`, $`\nabla` a reference
connection on $`Q`, $`F\in\operatorname{Force}^1(D)`, and
$`I\subseteq\mathbb R` a nonempty open interval.
An admissible history $`\gamma\in\operatorname{Adm}_D(I)` satisfies
the _Newtonian principle for $`(g,\nabla,F)`_ if and only if


$$`\forall t\in I,\qquad
 g_{\gamma(t)}^\flat[A_{\nabla,\gamma}(t)]=F(\ell_\gamma(t)).`



:::aocm_links
[Paper, p. 25](/../output/pdf/aocm.pdf#page=25) · {bpref "lean:AOCM.NewtonianPrinciple"}[`NewtonianPrinciple`]
:::
::::

::::aocm_block "Definition" "4.9" "Newtonian model" "paper-4-9"
A _Newtonian model_ is a tuple $`\mathcal M_F=(Q,D,g,\nabla,F)`
with


$$`\begin{aligned}
&Q\text{ a configuration manifold},\\
&D\subseteq\mathcal E_Q\text{ an evolution domain},\\
&g\text{ a mass metric on }Q,\\
&\nabla\text{ a reference connection on }Q,\\
&F\in\operatorname{Force}^1(D).
\end{aligned}`


Its principle is the Newtonian principle.

:::aocm_links
[Paper, p. 25](/../output/pdf/aocm.pdf#page=25) · {bpref "lean:AOCM.NewtonianModel"}[`NewtonianModel`] · {bpref "lean:AOCM.NewtonianModel.IsMotion"}[`NewtonianModel.IsMotion`]
:::
::::

:::aocm_block "Remark" "" "" ""
The name “Newtonian” refers to the covariant force–acceleration
equation. The definition supplies no preferred Cartesian inertial
frame and imposes no action–reaction condition.
:::

:::aocm_block "Remark" "" "" ""
The entries $`g,\nabla,F` are supplied data. The definition does not
measure them or derive an interaction law from observed acceleration.
Theorem [4.13](/chapter-4/#paper-4-13) will show that these entries
determine a unique evolution law. Whether the supplied force describes
the intended interaction is a separate physical question ([Simon 1954](/references/#cite-simon1954)).
Hamel separates the determination of forces from the force–acceleration
relation ([Hamel 1927](/references/#cite-hamel1927), Section II.a, axioms I.e–I.f);
Feynman emphasizes the need for independent information about forces
([Feynman et al. 1963](/references/#cite-feynman1963force), Section 12–1). Wilczek's discussion of the
information needed to use $`F=ma` emphasizes this same need to
specify more than the force–acceleration relation ([Wilczek 2004](/references/#cite-wilczek2004)).
:::

::::aocm_block "Definition" "4.10" "Newtonian motion" "paper-4-10"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model and
$`I\subseteq\mathbb R` a nonempty open interval.
The _Newtonian motions of $`\mathcal M_F` on $`I`_ form


$$`\operatorname{Mot}_{\mathcal M_F}(I):=
\left\{\gamma\in\operatorname{Adm}_D(I):
\forall t\in I,\quad
 g_{\gamma(t)}^\flat[A_{\nabla,\gamma}(t)]=F(\ell_\gamma(t))
\right\}.`



:::aocm_links
[Paper, p. 26](/../output/pdf/aocm.pdf#page=26) · {bpref "lean:AOCM.NewtonianModel.IsMotion"}[`NewtonianModel.IsMotion`] · {bpref "lean:AOCM.NewtonianModel.Motion"}[`NewtonianModel.Motion`]
:::
::::

:::aocm_block "Remark" "" "" ""
The Newtonian principle selects motions from admissible histories;
it is not asserted for every admissible history. Adopting this
principle for a physical system is a physical hypothesis.
The realization theorem establishes its mathematical representation.
:::

:::aocm_block "Notation" "" "Newtonian realization" "not-newtonian-realization"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model and
$`\mathscr E=(TQ,D,\Gamma)` an evolution model.
For every nonempty open interval $`I\subseteq\mathbb R`, put


$$`\ell_I:\operatorname{Mot}_{\mathcal M_F}(I)\to C^1(I,D),\qquad
\ell_I(\gamma):=\ell_\gamma.`


Write


$$`\mathscr E\mathrel{⤇}\mathcal M_F
\quad\Longleftrightarrow\quad
\mathscr E\mathrel{⤇}_{\ell}(\operatorname{Mot}_{\mathcal M_F}(I))_I,
\qquad \ell:=(\ell_I)_I.`


:::

# Force–dynamics correspondence
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "4.11" "Covariant acceleration of a second-order field" "paper-4-11"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`\nabla` a reference connection on $`Q`, and
$`\Gamma\in\operatorname{SODE}^1(D)`. Put
$`\mathscr E:=(TQ,D,\Gamma)`. For $`z\in D`, let
$`\gamma_z\in\operatorname{Mot}_{\mathscr E,Q}(I_z)` be its unique
maximal configuration motion with initial state $`z`.
The _covariant acceleration of the second-order field $`\Gamma`
relative to $`\nabla`_ is


$$`A_\nabla^\Gamma(z):=A_{\nabla,\gamma_z}(\tau_D(z))\in T_{\pi_D(z)}Q.`



:::aocm_links
[Paper, p. 26](/../output/pdf/aocm.pdf#page=26) · {bpref "lean:AOCM.ReferenceConnection.lawAcceleration"}[`ReferenceConnection.lawAcceleration`] · {bpref "lean:AOCM.MaximalMotion.initialTime"}[`MaximalMotion.initialTime`] · {bpref "lean:AOCM.MaximalMotion.state_initialTime"}[`MaximalMotion.state_initialTime`] · {bpref "lean:AOCM.ReferenceConnection.lawAcceleration_eq_local"}[`ReferenceConnection.lawAcceleration_eq_local`]
:::
::::

:::aocm_proof
The $`C^1` criterion in Theorem [2.10](/chapter-2/#paper-2-10) makes
$`(TQ,D,\Gamma)` an evolution model.
Theorem [3.6](/chapter-3/#paper-3-6) supplies the unique
maximal configuration motion through each $`z\in D`.
:::

::::aocm_block "Definition" "4.12" "Force associated with a second-order field" "paper-4-12"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`g` a mass metric on $`Q`,
$`\nabla` a reference connection on $`Q`, and
$`\Gamma\in\operatorname{SODE}^1(D)`. The
_force family associated with the second-order field $`\Gamma`
relative to $`g,\nabla`_ is


$$`F_{g,\nabla}^\Gamma(z):=g_{\pi_D(z)}^\flat(A_\nabla^\Gamma(z))
\in T_{\pi_D(z)}^*Q,\qquad z\in D.`



:::aocm_links
[Paper, p. 26](/../output/pdf/aocm.pdf#page=26) · {bpref "lean:AOCM.MassMetric.associatedForce"}[`MassMetric.associatedForce`] · {bpref "lean:AOCM.MassMetric.associatedForce_apply"}[`MassMetric.associatedForce_apply`] · {bpref "lean:AOCM.MassMetric.associatedForce_on_motion"}[`MassMetric.associatedForce_on_motion`]
:::
::::

::::aocm_block "Theorem" "4.13" "Force–dynamics correspondence" "paper-4-13"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain,
$`g` a mass metric on $`Q`, and $`\nabla` a reference connection on $`Q`.
For these fixed data, the _force–dynamics correspondence_


$$`\operatorname{SODE}^1(D)\longrightarrow\operatorname{Force}^1(D),
\qquad \Gamma\longmapsto F_{g,\nabla}^\Gamma`


is a bijection.

:::aocm_links
[Paper, p. 27](/../output/pdf/aocm.pdf#page=27) · {bpref "lean:AOCM.MassMetric.associatedForce_bijective"}[`MassMetric.associatedForce_bijective`] · {bpref "lean:AOCM.MassMetric.associatedForce_injective"}[`MassMetric.associatedForce_injective`] · {bpref "lean:AOCM.MassMetric.associatedForce_lawOfForce"}[`MassMetric.associatedForce_lawOfForce`] · {bpref "lean:AOCM.MassMetric.lawOfForce_associatedForce"}[`MassMetric.lawOfForce_associatedForce`]
:::
::::

:::aocm_proof
Proposition [A.4](/chapter-a/#paper-A-4) and smoothness of $`g` show that
the displayed map takes values in $`\operatorname{Force}^1(D)`.
Fix a chart $`\varphi` and a prescribed $`F\in\operatorname{Force}^1(D)`.
For $`\widehat z=(t,(x,u))\in\widehat D_\varphi`, set
$`z:=\widehat\varphi^{-1}(\widehat z)` and $`q:=\pi_D(z)`.
Define the components by


$$`g_{ij}(x):=g_q(\partial_{x^i}|_q,\partial_{x^j}|_q),\qquad
F_j(z):=F(z)[\partial_{x^j}|_q],\qquad
(g^{ij}(x)):=(g_{ij}(x))^{-1}.`


The required local acceleration is


$$`a_\varphi^k(\widehat z)
=\sum_j g^{kj}(x)F_j(z)-\sum_{i,j}C^k_{ij}(x)u^iu^j.`


Write $`C_x[u,u]` for the vector with components
$`\sum_{i,j}C^k_{ij}(x)u^iu^j`.
For an overlapping chart $`\psi`, put $`f:=\psi\circ\varphi^{-1}`
on the overlap. The connection-coefficient transformation is


$$`\widetilde C_{f(x)}[Df_xu,Df_xu]
 =Df_x C_x[u,u]-D^2f_x[u,u].`


Since $`g^\sharp F` transforms as a tangent vector,
these local acceleration coefficients satisfy the transformation rule
in Proposition [A.1](/chapter-a/#paper-A-1).
Proposition [A.2](/chapter-a/#paper-A-2) gives a unique global second-order field.
Proposition [A.3](/chapter-a/#paper-A-3) shows that its associated force is
$`F`, and that every preimage must have the displayed local coefficients.
:::

:::aocm_block "Remark" "" "" ""
The force–dynamics correspondence has an established geometric
antecedent. Mu\ noz D\'iaz relates second-order fields to horizontal
one-forms and to covariant acceleration
([Muñoz Díaz 2008](/references/#cite-munozdiaz2008), Theorems 1.3 and 1.7).
Alonso-Blanco and Mu\ noz-D\'iaz state the correspondence with the
force sign used here ([Alonso-Blanco and Muñoz-Díaz 2018](/references/#cite-alonsomunoz2018), Theorem 2.1).
Their autonomous construction uses the metric's geodesic field as
reference. Mu\ noz D\'iaz also describes the classical addition of an
external time variable with $`\dot t=1`
([Muñoz Díaz 2008](/references/#cite-munozdiaz2008), Introduction, p. 2).
Theorem [4.13](/chapter-4/#paper-4-13) writes the
correspondence for $`C^1` laws on an open domain in $`\mathbb R\times TQ`
and an independently specified $`\nabla`. These choices make the
assumptions explicit; they do not establish a new correspondence principle.
:::

:::aocm_block "Remark" "" "" ""
The variational construction starts with a Lagrangian on the tangent
bundle and obtains Euler–Lagrange equations from Hamilton's principle
([Marsden and Ratiu 1999](/references/#cite-marsden1999introduction), Section 7.1).
The correspondence represents a law by a force; it does not construct
a regular Lagrangian whose Euler–Lagrange equations reproduce that law
without an additional force term. Even for smooth laws, this inverse
problem requires a compatible, nonsingular velocity Hessian, not
necessarily the supplied mass metric
([Bucataru and Constantinescu 2010](/references/#cite-bucataruconstantinescu2010), Sections 4.1 and 5.2).
Local and global existence of such a Lagrangian are
separate questions.
:::

:::aocm_block "Remark" "" "" ""
Damping alone does not exclude a variational representation. Kanai's explicitly time-dependent Hamiltonian
represents a linearly damped oscillator ([Kanai 1948](/references/#cite-kanai1948), pp. 440–441).
The [Caldirola–Kanai Lagrangian example](/chapter-9/#paper-9-ex2)
and its [Hamiltonian counterpart](/chapter-10/#paper-10-ex3)
verify these descriptions and distinguish their energies from
mechanical energy.
:::

::::aocm_block "Definition" "4.14" "Newtonian evolution field" "paper-4-14"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`g` a mass metric on $`Q`,
$`\nabla` a reference connection on $`Q`, and
$`F\in\operatorname{Force}^1(D)`.
The _Newtonian evolution field determined by $`F` relative to
$`g,\nabla`_ is the unique field
$`\Gamma_{g,\nabla,F}\in\operatorname{SODE}^1(D)` supplied by
Theorem [4.13](/chapter-4/#paper-4-13), satisfying


$$`F_{g,\nabla}^{\Gamma_{g,\nabla,F}}=F.`



:::aocm_links
[Paper, p. 28](/../output/pdf/aocm.pdf#page=28) · {bpref "lean:AOCM.MassMetric.lawOfForce"}[`MassMetric.lawOfForce`] · {bpref "lean:AOCM.MassMetric.lawOfForce_acceleration"}[`MassMetric.lawOfForce_acceleration`] · {bpref "lean:AOCM.MassMetric.lawOfForce_coordinate_equation"}[`MassMetric.lawOfForce_coordinate_equation`] · {bpref "lean:AOCM.MassMetric.existsUnique_lawOfForce"}[`MassMetric.existsUnique_lawOfForce`]
:::
::::

::::aocm_block "Proposition" "4.15" "Newton's equation (covariant form)" "paper-4-15"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\gamma\in\operatorname{Adm}_D(I)`. Then


$$`\bigl[\forall t\in I,\quad
\dot\ell_\gamma(t)=\Gamma_{g,\nabla,F}(\ell_\gamma(t))\bigr]
\quad\Longleftrightarrow\quad
\gamma\in\operatorname{Mot}_{\mathcal M_F}(I).`



:::aocm_links
[Paper, p. 28](/../output/pdf/aocm.pdf#page=28) · {bpref "lean:AOCM.NewtonianModel.isMotion_iff_Newton"}[`NewtonianModel.isMotion_iff_Newton`] · {bpref "lean:AOCM.MassMetric.isMotion_iff_Newton"}[`MassMetric.isMotion_iff_Newton`] · {bpref "lean:AOCM.ReferenceConnection.connector_stateTangent"}[`ReferenceConnection.connector_stateTangent`]
:::
::::

:::aocm_proof
Work on any subinterval whose history lies in a chart, and put
$`\xi:=\varphi\circ\gamma`. The acceleration formula in the proof of
Theorem [4.13](/chapter-4/#paper-4-13) makes the lifted equation equivalent to


$$`\ddot\xi^k(t)+\sum_{i,j}C^k_{ij}(\xi(t))\dot\xi^i(t)\dot\xi^j(t)
=\sum_j g^{kj}(\xi(t))F_j(\ell_\gamma(t)).`


Here $`F_j` denotes the $`j`-th force component in the chosen chart.
By Proposition [4.4](/chapter-4/#paper-4-4), this is precisely
$`g_{\gamma(t)}^\flat[A_{\nabla,\gamma}(t)]=F(\ell_\gamma(t))`.
Charts cover the history, so it is equivalent to the Newtonian principle.
:::

::::aocm_block "Theorem" "4.16" "Newtonian realization" "paper-4-16"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model.
The field $`\Gamma_{g,\nabla,F}` is the unique evolution field
$`\Gamma` on $`D` satisfying


$$`\mathscr E=(TQ,D,\Gamma)\text{ is an evolution model},
\qquad \mathscr E\mathrel{⤇}\mathcal M_F.`



:::aocm_links
[Paper, p. 28](/../output/pdf/aocm.pdf#page=28) · {bpref "lean:AOCM.NewtonianModel.toEvolutionModel_motion_iff"}[`NewtonianModel.toEvolutionModel_motion_iff`] · {bpref "lean:AOCM.NewtonianModel.realizes"}[`NewtonianModel.realizes`] · {bpref "lean:AOCM.NewtonianModel.realizesModel"}[`NewtonianModel.realizesModel`] · {bpref "lean:AOCM.NewtonianModel.realization_unique"}[`NewtonianModel.realization_unique`] · {bpref "lean:AOCM.NewtonianModel.existsUnique_realization"}[`NewtonianModel.existsUnique_realization`]
:::
::::

:::aocm_proof
Theorem [4.13](/chapter-4/#paper-4-13) gives
$`\Gamma_{g,\nabla,F}\in\operatorname{SODE}^1(D)`.
By Theorem [2.10](/chapter-2/#paper-2-10),
$`\mathscr E=(TQ,D,\Gamma_{g,\nabla,F})` is an evolution model.
Proposition [4.15](/chapter-4/#paper-4-15) identifies its configuration
motions with $`\operatorname{Mot}_{\mathcal M_F}(I)` for every
nonempty open interval $`I\subseteq\mathbb R`.
Proposition [2.15](/chapter-2/#paper-2-15) therefore gives


$$`\{\ell_\gamma:\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)\}
=\operatorname{Mot}_{\mathscr E}(I).`


Thus $`\mathscr E\mathrel{⤇}\mathcal M_F`.
Proposition [2.21](/chapter-2/#paper-2-21) proves uniqueness of the field.
:::

::::aocm_block "Definition" "4.17" "Associated evolution model (Newtonian)" "paper-4-17"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model.
Its _associated evolution model_ is


$$`\mathscr E_{\mathcal M_F}:=(TQ,D,\Gamma_{g,\nabla,F}).`



:::aocm_links
[Paper, p. 28](/../output/pdf/aocm.pdf#page=28) · {bpref "lean:AOCM.NewtonianModel.toEvolutionModel"}[`NewtonianModel.toEvolutionModel`] · {bpref "lean:AOCM.NewtonianModel.toEvolutionModel_isSecondOrder"}[`NewtonianModel.toEvolutionModel_isSecondOrder`] · {bpref "lean:AOCM.NewtonianModel.toEvolutionModel_field"}[`NewtonianModel.toEvolutionModel_field`]
:::
::::

::::aocm_block "Proposition" "4.18" "Newtonian–evolution motion correspondence" "paper-4-18"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model and
$`I\subseteq\mathbb R` a nonempty open interval. The map


$$`\operatorname{Mot}_{\mathcal M_F}(I)
\longrightarrow\operatorname{Mot}_{\mathscr E_{\mathcal M_F}}(I),
\qquad\gamma\longmapsto\ell_\gamma`


is a bijection with inverse $`\eta\mapsto\pi_D\circ\eta`.

:::aocm_links
[Paper, p. 28](/../output/pdf/aocm.pdf#page=28) · {bpref "lean:AOCM.NewtonianModel.motionEquiv_bijective"}[`NewtonianModel.motionEquiv_bijective`] · {bpref "lean:AOCM.NewtonianModel.motionEquiv_curve"}[`NewtonianModel.motionEquiv_curve`]
:::
::::

:::aocm_proof
Theorem [4.16](/chapter-4/#paper-4-16) and
Proposition [2.18](/chapter-2/#paper-2-18) give the bijection.
Projection gives $`\pi_D\circ\ell_\gamma=\gamma`.
:::

::::aocm_block "Proposition" "4.19" "Maximality under Newtonian realization" "paper-4-19"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`.
The lift $`\ell_\gamma` is maximal for $`\mathscr E_{\mathcal M_F}`
if and only if


$$`\begin{gathered}
\forall J\supseteq I\text{ nonempty open interval},\quad
\forall\widetilde\gamma\in\operatorname{Mot}_{\mathcal M_F}(J),\\
\widetilde\gamma|_I=\gamma\quad\Longrightarrow\quad J=I.
\end{gathered}`



:::aocm_links
[Paper, p. 29](/../output/pdf/aocm.pdf#page=29) · {bpref "lean:AOCM.NewtonianModel.motionEquiv_restrict"}[`NewtonianModel.motionEquiv_restrict`] · {bpref "lean:AOCM.NewtonianModel.motionEquiv_extends_iff"}[`NewtonianModel.motionEquiv_extends_iff`] · {bpref "lean:AOCM.NewtonianModel.motionEquiv_isMaximal_iff"}[`NewtonianModel.motionEquiv_isMaximal_iff`]
:::
::::

:::aocm_proof
The lift and the inverse in
Proposition [4.18](/chapter-4/#paper-4-18) commute with
restriction. Hence an extension of either motion determines an
extension of the other on the same interval.
:::

# Force reconstruction along a history
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "4.20" "Reconstructed force history" "paper-4-20"
Let $`Q` be a configuration manifold, $`g` a mass metric on $`Q`,
$`\nabla` a reference connection on $`Q`, $`I\subseteq\mathbb R` a nonempty
open interval, and $`\gamma\in C^2(I,Q)`.
The _reconstructed force history along $`\gamma` relative to
$`g,\nabla`_ is


$$`G_{g,\nabla,\gamma}(t)
 :=g_{\gamma(t)}^\flat[A_{\nabla,\gamma}(t)]
 \in T_{\gamma(t)}^*Q,\qquad t\in I.`



:::aocm_links
[Paper, p. 29](/../output/pdf/aocm.pdf#page=29) · {bpref "lean:AOCM.MassMetric.reconstructedForce"}[`MassMetric.reconstructedForce`] · {bpref "lean:AOCM.MassMetric.reconstructedForce_apply"}[`MassMetric.reconstructedForce_apply`] · {bpref "lean:AOCM.MassMetric.reconstructedForce_eq_prescribed_iff"}[`MassMetric.reconstructedForce_eq_prescribed_iff`]
:::
::::

:::aocm_block "Remark" "" "" ""
Reconstructing a force history separately for each $`C^2` curve $`\gamma`
imposes no restriction on the curves. It does not specify a $`C^1`
force law on $`D`. A prescribed law $`F` selects motions by requiring
that reconstructed history to equal $`F\circ\ell_\gamma`
([Simon 1954](/references/#cite-simon1954); [Feynman et al. 1963](/references/#cite-feynman1963force)).
Even when a compatible law exists, agreement along one history
constrains its values only on the visited states.
:::
