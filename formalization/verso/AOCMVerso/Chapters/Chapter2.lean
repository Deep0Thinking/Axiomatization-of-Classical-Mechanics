import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "2. Evolution Models and Configuration Motions" =>
%%%
tag := "chapter-2"
file := "chapter-2"
htmlSplit := .never
number := false
%%%

# Evolution with a normalized clock
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Notation" "" "Vector fields" "prereq-vector-fields"
A vector field on a smooth manifold $`M` is written as a family
$`X(x)\in T_xM`. The notation $`X\in\mathfrak X^r(M)`, for
$`r\in\mathbb N\cup\{\infty\}`, means that the associated section
$`x\mapsto(x,X(x))` is $`C^r`
([Lee 2013](/references/#cite-lee2013smooth), Chapters 8–9).
:::

::::aocm_block "Definition" "2.1" "Evolution field" "paper-2-1"
Let $`S` be a state manifold and $`D\subseteq\mathbb R\times S`
an evolution domain. A family $`\Gamma=(\Gamma(z))_{z\in D}`,
with $`\Gamma(z)\in T_zD` for every $`z\in D`, is called an
_evolution field on $`D`_ if and only if


$$`\forall z=(t,s)\in D,\qquad
T_z\tau_D[\Gamma(z)]=\mathbf 1_t.`


Here $`T_z\tau_D:T_zD\to T_t\mathbb R`, and
$`\mathbf 1_t\in T_t\mathbb R` is the unit time vector.

:::aocm_links
[Paper, p. 12](/../output/pdf/aocm.pdf#page=12) · {bpref "lean:AOCM.EvolutionField"}[`EvolutionField`]
:::
::::

::::aocm_block "Definition" "2.2" "Evolution equation" "paper-2-2"
Let $`S` be a state manifold, $`D\subseteq\mathbb R\times S` an evolution
domain, $`\Gamma` an evolution field on $`D`, and $`J\subseteq\mathbb R`
a nonempty open interval. A curve $`c\in C^1(J,D)` satisfies the
_evolution equation of $`\Gamma`_ if and only if


$$`\forall r\in J,\qquad T_rc[\mathbf 1_r]=\Gamma(c(r)).`


The equality is in $`T_{c(r)}D`.

:::aocm_links
[Paper, p. 12](/../output/pdf/aocm.pdf#page=12) · {bpref "lean:AOCM.EvolutionField.SatisfiesEquation"}[`EvolutionField.SatisfiesEquation`]
:::
::::

::::aocm_block "Definition" "2.3" "Local existence" "paper-2-3"
Let $`S` be a state manifold, $`D\subseteq\mathbb R\times S` an evolution
domain, and $`\Gamma` an evolution field on $`D`.
The field $`\Gamma` has _local existence_ if and only if


$$`\forall z_0\in D,\quad
\exists J\ni0,\quad\exists c\in C^1(J,D),\quad
c(0)=z_0,\quad
\forall r\in J,\quad \dot c(r)=\Gamma(c(r)),`


where $`J\subseteq\mathbb R` is a nonempty open interval.

:::aocm_links
[Paper, p. 12](/../output/pdf/aocm.pdf#page=12) · {bpref "lean:AOCM.EvolutionField.HasLocalExistence"}[`EvolutionField.HasLocalExistence`] · {bpref "lean:AOCM.EvolutionField.exists_motion_through"}[`EvolutionField.exists_motion_through`] · {bpref "lean:AOCM.EvolutionField.hasLocalExistence_iff"}[`EvolutionField.hasLocalExistence_iff`] · {bpref "lean:AOCM.EvolutionField.exists_motion_of_integralCurveAt"}[`EvolutionField.exists_motion_of_integralCurveAt`]
:::
::::

::::aocm_block "Definition" "2.4" "Local uniqueness" "paper-2-4"
Let $`S` be a state manifold, $`D\subseteq\mathbb R\times S` an evolution
domain, and $`\Gamma` an evolution field on $`D`.
The field $`\Gamma` has _local uniqueness_ if and only if,
for all nonempty open intervals $`J,K\subseteq\mathbb R`, integral curves
$`c\in C^1(J,D)`, $`d\in C^1(K,D)` of $`\Gamma`, and
$`r_0\in J\cap K`,


$$`c(r_0)=d(r_0)
\quad\Longrightarrow\quad
\exists V\ni r_0,\quad V\subseteq J\cap K,\quad c|_V=d|_V,`


where $`V` is a nonempty open interval.

:::aocm_links
[Paper, p. 12](/../output/pdf/aocm.pdf#page=12) · {bpref "lean:AOCM.EvolutionField.HasLocalUniqueness"}[`EvolutionField.HasLocalUniqueness`] · {bpref "lean:AOCM.EvolutionModel.Motion.eq_on_overlap"}[`EvolutionModel.Motion.eq_on_overlap`] · {bpref "lean:AOCM.EvolutionField.hasLocalUniqueness_iff"}[`EvolutionField.hasLocalUniqueness_iff`]
:::
::::

::::aocm_block "Definition" "2.5" "Evolution model" "paper-2-5"
A tuple $`\mathscr E=(S,D,\Gamma)` is called an
_evolution model_ if and only if


$$`\begin{aligned}
&S\text{ is a state manifold},\\
&D\subseteq\mathbb R\times S\text{ is an evolution domain},\\
&\Gamma\text{ is an evolution field on }D,\\
&\Gamma\text{ has local existence and local uniqueness}.
\end{aligned}`



:::aocm_links
[Paper, p. 12](/../output/pdf/aocm.pdf#page=12) · {bpref "lean:AOCM.EvolutionModel"}[`EvolutionModel`] · {bpref "lean:AOCM.EvolutionModelOn"}[`EvolutionModelOn`] · {bpref "lean:AOCM.EvolutionField.IsLocallyDeterministic"}[`EvolutionField.IsLocallyDeterministic`]
:::
::::

::::aocm_block "Definition" "2.6" "Evolution motion" "paper-2-6"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model and
$`I\subseteq\mathbb R` a nonempty open interval.
The _evolution motions of $`\mathscr E` on $`I`_ form


$$`\operatorname{Mot}_{\mathscr E}(I):=
\left\{\eta\in C^1(I,D):
\forall t\in I,\quad
\tau_D(\eta(t))=t,\quad
T_t\eta[\mathbf 1_t]=\Gamma(\eta(t))
\right\}.`


The tangent equality is in $`T_{\eta(t)}D`.

:::aocm_links
[Paper, p. 13](/../output/pdf/aocm.pdf#page=13) · {bpref "lean:AOCM.EvolutionModel.Motion"}[`EvolutionModel.Motion`] · {bpref "lean:AOCM.EvolutionModel.IsMotion"}[`EvolutionModel.IsMotion`]
:::
::::

:::aocm_block "Remark" "" "" ""
The two local conditions require a classical motion through every
admitted state and require motions with the same initial state to
agree near that state. They are conditions on the displayed differential equation;
no independently chosen solution family is part of the tuple.
:::

:::aocm_block "Remark" "" "" ""
The field is not required to be continuous on $`D`. Motions remain
$`C^1`, so its restriction to each motion is that motion's
continuous tangent field. This does not assert continuity between
different motions.
:::

:::aocm_block "Remark" "" "" ""
Applying the structure to a physical system requires identifying its
state variables and clock and justifying both its law and its local
solvability and uniqueness. The mathematical definition does not
establish those physical claims ([Simon 1954](/references/#cite-simon1954))
([Sneed 1971](/references/#cite-sneed1971), pp. 110–111).
:::

::::aocm_block "Proposition" "2.7" "Clock identity" "paper-2-7"
Let $`S` be a state manifold, $`D\subseteq\mathbb R\times S`
an evolution domain, $`\Gamma` an evolution field on $`D`, and
$`J\subseteq\mathbb R` a nonempty open interval. Let
$`c\in C^1(J,D)` satisfy $`\dot c(r)=\Gamma(c(r))` for all $`r\in J`.
Then


$$`\forall r,r_0\in J,\qquad
\tau_D(c(r))=\tau_D(c(r_0))+(r-r_0).`



:::aocm_links
[Paper, p. 13](/../output/pdf/aocm.pdf#page=13) · {bpref "lean:AOCM.EvolutionField.time_eq_initial_add_interval"}[`EvolutionField.time_eq_initial_add_interval`]
:::
::::

:::aocm_proof
The chain rule and the unit time component give
$`(\tau_D\circ c)'(r)=1`. The function
$`r\mapsto\tau_D(c(r))-r` therefore has zero derivative on the
interval $`J` and is constant there.
:::

::::aocm_block "Definition" "2.8" "Local Lipschitz regularity (time–state charts)" "paper-2-8"
Let $`S` be a state manifold, $`D\subseteq\mathbb R\times S`
an evolution domain, and $`\Gamma` an evolution field on $`D`.
For each $`z_0\in D`, let
$`\varphi_{z_0}:V_{z_0}\to W_{z_0}\subseteq\mathbb R^{1+\dim S}`
be a smooth chart of $`D` with $`z_0\in V_{z_0}`. For
$`x\in W_{z_0}`, put


$$`\begin{aligned}
\Gamma_{z_0}&:W_{z_0}\to\mathbb R^{1+\dim S},\\
\Gamma_{z_0}(x)&:=
d(\varphi_{z_0})_{\varphi_{z_0}^{-1}(x)}
 [\Gamma(\varphi_{z_0}^{-1}(x))].
\end{aligned}`


The field $`\Gamma` is _locally Lipschitz in these charts_
if and only if, for every $`z_0\in D`, there are an open
$`B\subseteq W_{z_0}` containing $`\varphi_{z_0}(z_0)`
and $`K\geq0` such that


$$`\|\Gamma_{z_0}(x)-\Gamma_{z_0}(y)\|
\leq K\|x-y\|\qquad(x,y\in B).`



:::aocm_links
[Paper, p. 13](/../output/pdf/aocm.pdf#page=13) · {bpref "lean:AOCM.EvolutionField.IsLocallyLipschitz"}[`EvolutionField.IsLocallyLipschitz`]
:::
::::

::::aocm_block "Theorem" "2.9" "Picard–Lindelöf: local existence and uniqueness" "paper-2-9"
Let $`S` be a state manifold, $`D\subseteq\mathbb R\times S`
an evolution domain, and $`\Gamma` an evolution field on $`D`.
Suppose $`\Gamma` is locally Lipschitz in smooth charts
$`\varphi_z:V_z\to W_z\subseteq\mathbb R^{1+\dim S}` of $`D`,
with $`z\in V_z` for every $`z\in D`.
Then $`\mathscr E=(S,D,\Gamma)` is an evolution model.

:::aocm_links
[Paper, p. 14](/../output/pdf/aocm.pdf#page=14) · {bpref "lean:AOCM.EvolutionField.locallyWellPosed_of_isLocallyLipschitz"}[`EvolutionField.locallyWellPosed_of_isLocallyLipschitz`] · {bpref "lean:AOCM.exists_uniform_manifold_curves_of_localLipschitz"}[`exists_uniform_manifold_curves_of_localLipschitz`] · {bpref "lean:AOCM.isMIntegralCurveAt_eventuallyEq_of_localLipschitz"}[`isMIntegralCurveAt_eventuallyEq_of_localLipschitz`] · {bpref "lean:AOCM.EvolutionModel.exists_motion_through"}[`EvolutionModel.exists_motion_through`] · {bpref "lean:AOCM.EvolutionModel.Motion.eq_on_overlap"}[`EvolutionModel.Motion.eq_on_overlap`]
:::
::::

:::aocm_proof
Fix $`z_0=(t_0,s_0)\in D`. In a chart around $`z_0`, apply
the Picard–Lindel\"of theorem to the autonomous coordinate equation
$`\dot x=\Gamma_{z_0}(x)`. A small closed ball lies within
the Lipschitz neighborhood, and the coordinate field is bounded on
that ball. The theorem supplies a local integral curve
$`c:J\to D` with $`0\in J` and $`c(0)=z_0`, unique near
its initial parameter. Coordinate uniqueness gives local agreement
of any two integral curves meeting at the same parameter and state
$`z_0`. Since $`z_0` was arbitrary, the field has local existence
and local uniqueness.
:::

::::aocm_block "Theorem" "2.10" "Local existence and uniqueness (\\(C^1\\) fields)" "paper-2-10"
Let $`S` be a state manifold, $`D\subseteq\mathbb R\times S`
an evolution domain, and $`\Gamma\in\mathfrak X^1(D)`
an evolution field on $`D`.
Then $`\mathscr E=(S,D,\Gamma)` is an evolution model.

:::aocm_links
[Paper, p. 14](/../output/pdf/aocm.pdf#page=14) · {bpref "lean:AOCM.EvolutionModel.exists_motion_through"}[`EvolutionModel.exists_motion_through`] · {bpref "lean:AOCM.EvolutionModel.Motion.eq_on_overlap"}[`EvolutionModel.Motion.eq_on_overlap`] · {bpref "lean:AOCM.EvolutionField.locallyWellPosed_of_contMDiff"}[`EvolutionField.locallyWellPosed_of_contMDiff`]
:::
::::

:::aocm_proof
The derivative of a $`C^1` coordinate field is bounded on a
sufficiently small closed ball. The mean-value inequality gives
a Lipschitz bound there. Apply
Theorem [2.9](/chapter-2/#paper-2-9).
:::

:::aocm_block "Remark" "" "" ""
An evolution model supplies one instantaneous change for each admitted
time–state pair. It does not by itself specify mass, force, action,
or a symplectic form. Those belong to the mechanical models
introduced below.
:::

:::aocm_block "Remark" "" "" ""
Theorem [2.10](/chapter-2/#paper-2-10) gives a sufficient
regularity condition for constructing a model.
In finite dimensions, the Peano theorem gives local existence for
continuous fields ([Teschl 2012](/references/#cite-teschl2012ode), Theorem 2.19).
Definition [2.8](/chapter-2/#paper-2-8) bounds all coordinate
variables of $`D`, including time. It is a sufficient condition
stronger than the usual time-dependent criterion:
continuity together with local Lipschitz continuity in the state
variables, locally uniformly in time, also gives local uniqueness
([Teschl 2012](/references/#cite-teschl2012ode), Section 2.2). Continuity alone does not give
uniqueness. These regularity criteria are sufficient ways to verify
the model conditions; they are not additional defining assumptions.
:::

# Second-order fields and coordinates
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "2.11" "Second-order vector field" "paper-2-11"
Let $`Q` be a configuration manifold and
$`D\subseteq\mathcal E_Q` an evolution domain.
The _$`C^1` second-order vector fields on $`D`_ form


$$`\operatorname{SODE}^1(D):=
\left\{\Gamma\in\mathfrak X^1(D):
\begin{array}{l}
\forall z=(t,(q,v_q))\in D,\\
T_z\tau_D[\Gamma(z)]=\mathbf1_t,\quad
T_z\pi_D[\Gamma(z)]=v_q
\end{array}
\right\}.`


Here $`T_z\tau_D:T_zD\to T_t\mathbb R` and
$`T_z\pi_D:T_zD\to T_qQ`.

:::aocm_links
[Paper, p. 14](/../output/pdf/aocm.pdf#page=14) · {bpref "lean:AOCM.EvolutionField.IsSecondOrder"}[`EvolutionField.IsSecondOrder`] · {bpref "lean:AOCM.EvolutionModel.IsSecondOrder"}[`EvolutionModel.IsSecondOrder`] · {bpref "lean:AOCM.SecondOrderField"}[`SecondOrderField`]
:::
::::

:::aocm_block "Remark" "" "" ""
For an evolution model $`\mathscr E=(TQ,D,\Gamma)`, the clock
condition already holds. The second-order condition is
$`T_z\pi_D[\Gamma(z)]=v_q`: the recorded velocity must equal the
rate of change of configuration. The remaining components specify how
velocity changes. This is a property relative to the chosen configuration
manifold $`Q`, not a separate kind of model data.
The term _second-order_ refers to the resulting configuration
equation; Proposition [2.13](/chapter-2/#paper-2-13) gives its coordinate form.
:::

:::aocm_block "Remark" "" "" ""
The class $`\operatorname{SODE}^1(D)` also requires $`C^1`
regularity; the mechanical constructors below take values in this class.
For the $`C^1` second-order fields used here,
Theorem [2.10](/chapter-2/#paper-2-10) verifies the model conditions.
:::

:::aocm_block "Remark" "" "" ""
The restriction to time, configuration, and velocity enters through
$`D\subseteq\mathbb R\times TQ` together with the choice of a single-valued
field $`\Gamma` on $`D`. For a fixed model, the state
$`(t,(q,v_q))` prescribes one instantaneous change; no independent
acceleration, internal variable, or past history is an additional
argument. A prescribed external drive may be encoded in the time
dependence, so state sufficiency does not imply isolation.
An unresolved influence requires a richer description unless its
effect is already fixed by these data. Eliminating environmental
variables can produce memory terms ([Zwanzig 1973](/references/#cite-zwanzig1973)).
Here state sufficiency is a restriction on the model class.
:::

:::aocm_block "Remark" "" "" ""
Kirchhoff already prescribes acceleration as a function of position,
velocity, and time, with initial position and velocity supplied
([Kirchhoff 1876](/references/#cite-kirchhoff1876), Lecture I, §4, p. 5).
Landau and Lifshitz take positions and velocities to specify the
mechanical state and motivate a Lagrangian depending on these variables
and time ([Landau and Lifshitz 1976](/references/#cite-landau1976mechanics), §§1–2).
:::

::::aocm_block "Definition" "2.12" "Induced state coordinates" "paper-2-12"
Let $`Q` be a configuration manifold of dimension $`n`,
$`D\subseteq\mathcal E_Q` an evolution domain, and
$`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^n` a chart of $`Q`,
with $`D_{\mathcal U}:=\pi_D^{-1}(\mathcal U)\neq\varnothing`.
Set


$$`\widehat D_\varphi:=
\left\{\bigl(t,(\varphi(q),d\varphi_q(v_q))\bigr):
(t,(q,v_q))\in D_{\mathcal U}\right\}.`


The _induced state coordinates_ are the chart
$`\widehat\varphi:D_{\mathcal U}\to\widehat D_\varphi` defined by


$$`\widehat\varphi\bigl((t,(q,v_q))\bigr)
 :=\bigl(t,(\varphi(q),d\varphi_q[v_q])\bigr).`



:::aocm_links
[Paper, p. 15](/../output/pdf/aocm.pdf#page=15) · {bpref "lean:AOCM.ConfigurationChart"}[`ConfigurationChart`] · {bpref "lean:AOCM.ConfigurationChart.stateChart"}[`ConfigurationChart.stateChart`] · {bpref "lean:AOCM.ConfigurationChart.stateChart_apply"}[`ConfigurationChart.stateChart_apply`] · {bpref "lean:AOCM.ConfigurationChart.stateChart_target"}[`ConfigurationChart.stateChart_target`] · {bpref "lean:AOCM.ConfigurationChart.stateChart_smooth"}[`ConfigurationChart.stateChart_smooth`] · {bpref "lean:AOCM.ConfigurationChart.stateChart_symm_smooth"}[`ConfigurationChart.stateChart_symm_smooth`] · {bpref "lean:AOCM.ConfigurationChart.stateChart_derivative_injective"}[`ConfigurationChart.stateChart_derivative_injective`]
:::
::::

::::aocm_block "Proposition" "2.13" "Coordinate characterization of second-order fields" "paper-2-13"
Let $`Q` be a configuration manifold of dimension $`n`,
$`D\subseteq\mathcal E_Q` an evolution domain, and
$`\Gamma\in\mathfrak X^1(D)`.
Then $`\Gamma\in\operatorname{SODE}^1(D)` if and only if, for every
chart $`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^n` with
$`D_{\mathcal U}\neq\varnothing`, there is a unique
$`a_\varphi\in C^1(\widehat D_\varphi,\mathbb R^n)` such that


$$`\forall z\in D_{\mathcal U},\qquad
 d\widehat\varphi_z[\Gamma(z)]
 =\bigl(1,(u,a_\varphi(\widehat z))\bigr),
 \qquad \widehat z:=\widehat\varphi(z)=(t,(x,u)).`



:::aocm_links
[Paper, p. 15](/../output/pdf/aocm.pdf#page=15) · {bpref "lean:AOCM.ConfigurationChart.secondOrder_iff_coordinate_accelerations"}[`ConfigurationChart.secondOrder_iff_coordinate_accelerations`] · {bpref "lean:AOCM.ConfigurationChart.existsUnique_acceleration"}[`ConfigurationChart.existsUnique_acceleration`] · {bpref "lean:AOCM.ConfigurationChart.coordinateField_contMDiff"}[`ConfigurationChart.coordinateField_contMDiff`]
:::
::::

:::aocm_proof
Suppose $`\Gamma\in\operatorname{SODE}^1(D)`.
Fix a chart $`\varphi` as in the statement and
$`z=(t,(q,v_q))\in D_{\mathcal U}`. Write
$`d\widehat\varphi_z[\Gamma(z)]=(b,(c,a))`.
The defining conditions and the chain rule give


$$`b=d(\tau_D)_z[\Gamma(z)]=1,\qquad
c=d\varphi_q[T_z\pi_D(\Gamma(z))]=d\varphi_q(v_q)=u.`


The remaining components determine exactly the $`C^1` map
$`a_\varphi`.
Conversely, the displayed coordinate form gives


$$`d(\tau_D)_z[\Gamma(z)]=1,\qquad
d\varphi_q[T_z\pi_D(\Gamma(z))]=d\varphi_q(v_q).`


The canonical map $`\iota_t:\mathbb R\to T_t\mathbb R` sends $`1` to
$`\mathbf 1_t`, and $`d\varphi_q` is invertible. Hence
$`T_z\tau_D[\Gamma(z)]=\mathbf 1_t` and
$`T_z\pi_D[\Gamma(z)]=v_q`. Charts cover $`Q`, so these
identities hold throughout $`D`.
:::

:::aocm_block "Remark" "" "" ""
The coordinate form $`(1,(u,a_\varphi))` is the usual
_time-dependent semispray_ form. Bucataru and Constantinescu
([Bucataru and Constantinescu 2010](/references/#cite-bucataruconstantinescu2010), Section 2.1) use a first jet bundle;
for the product bundle $`\mathbb R\times Q\to\mathbb R`, it identifies with
$`\mathbb R\times TQ`. Their coefficients $`-2G^i` are our
$`a_\varphi^i`. We use the same second-order condition on an open
domain and require only $`C^1` regularity.
:::

# Configuration motions
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "2.14" "Configuration motion" "paper-2-14"
Let $`Q` be a configuration manifold and $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`.
Let $`I\subseteq\mathbb R` be a nonempty open interval.
The _configuration motions of $`\mathscr E` relative to $`Q`
on $`I`_ form


$$`\operatorname{Mot}_{\mathscr E,Q}(I):=
\{\gamma\in\operatorname{Adm}_D(I):
\ell_\gamma\in\operatorname{Mot}_{\mathscr E}(I)\}.`



:::aocm_links
[Paper, p. 16](/../output/pdf/aocm.pdf#page=16) · {bpref "lean:AOCM.EvolutionModel.IsConfigurationMotion"}[`EvolutionModel.IsConfigurationMotion`] · {bpref "lean:AOCM.EvolutionModel.ConfigurationMotion"}[`EvolutionModel.ConfigurationMotion`] · {bpref "lean:AOCM.EvolutionModelOn.isConfigurationMotion_iff"}[`EvolutionModelOn.isConfigurationMotion_iff`]
:::
::::

::::aocm_block "Proposition" "2.15" "Configuration–evolution motion correspondence" "paper-2-15"
Let $`Q` be a configuration manifold and $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`.
For every nonempty open interval $`I\subseteq\mathbb R`, the time–state lift
is a bijection


$$`\operatorname{Mot}_{\mathscr E,Q}(I)
\longrightarrow\operatorname{Mot}_{\mathscr E}(I),
\qquad \gamma\longmapsto\ell_\gamma.`


Its inverse sends $`\eta` to $`\pi_D\circ\eta`.

:::aocm_links
[Paper, p. 16](/../output/pdf/aocm.pdf#page=16) · {bpref "lean:AOCM.EvolutionModel.configurationMotionEquiv_stateHistory"}[`EvolutionModel.configurationMotionEquiv_stateHistory`] · {bpref "lean:AOCM.EvolutionModel.configurationMotionEquiv_configurationMotionOfStateMotion"}[`EvolutionModel.configurationMotionEquiv_configurationMotionOfStateMotion`] · {bpref "lean:AOCM.EvolutionModel.configurationMotionOfStateMotion_configurationMotionEquiv"}[`EvolutionModel.configurationMotionOfStateMotion_configurationMotionEquiv`] · {bpref "lean:AOCM.EvolutionModel.existsUnique_configurationMotion"}[`EvolutionModel.existsUnique_configurationMotion`] · {bpref "lean:AOCM.EvolutionModel.configurationMotionEquiv_extends_iff"}[`EvolutionModel.configurationMotionEquiv_extends_iff`]
:::
::::

:::aocm_proof
A configuration motion satisfies the normalized state equation by
definition, and its configuration projection recovers the history.
Conversely, let $`\eta` be an evolution motion of
$`\mathscr E`, and put $`\gamma:=\pi_D\circ\eta`.
The second-order condition and the chain rule identify
$`\dot\gamma(t)` with the velocity recorded by $`\eta(t)`.
That recorded velocity has $`C^1` coordinate components, since
$`\eta` is $`C^1`; hence $`\gamma` is $`C^2`.
Time normalization then gives $`\ell_\gamma=\eta`.
Thus $`\gamma` is an admissible configuration motion, and the two
constructions are inverse.
:::

:::aocm_block "Remark" "" "" ""
The framework uses one definition of evolution model.
For configuration questions, the manifold
$`Q`, the identification $`S=TQ`, and the second-order condition
are additional data and hypotheses. They determine the projection
$`\pi_D` and allow an evolution motion to be recovered from a
configuration history. The notation $`\operatorname{Mot}_{\mathscr E,Q}(I)`
retains this choice of configuration space.
:::

::::aocm_block "Proposition" "2.16" "Equation of motion (coordinate form)" "paper-2-16"
Let $`Q` be a configuration manifold and $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`.
Let $`I\subseteq\mathbb R` be a nonempty open interval,
$`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^{\dim Q}` a chart of $`Q`,
and $`\gamma\in\operatorname{Adm}_D(I)` with
$`\gamma(I)\subseteq\mathcal U`. Let
$`a_\varphi\in C^1(\widehat D_\varphi,\mathbb R^{\dim Q})` be the
coordinate acceleration of $`\Gamma` characterized by
Proposition [2.13](/chapter-2/#paper-2-13), and put
$`\xi:=\varphi\circ \gamma`. Then


$$`\gamma\in\operatorname{Mot}_{\mathscr E,Q}(I)
\quad\Longleftrightarrow\quad
\forall t\in I,\quad
\ddot \xi(t)=a_\varphi\bigl((t,(\xi(t),\dot \xi(t)))\bigr).`



:::aocm_links
[Paper, p. 16](/../output/pdf/aocm.pdf#page=16) · {bpref "lean:AOCM.ConfigurationChart.isMotion_iff_coordinate_equation"}[`ConfigurationChart.isMotion_iff_coordinate_equation`] · {bpref "lean:AOCM.ConfigurationChart.stateHistory_derivative"}[`ConfigurationChart.stateHistory_derivative`] · {bpref "lean:AOCM.ConfigurationChart.coordinateHistory_state"}[`ConfigurationChart.coordinateHistory_state`]
:::
::::

:::aocm_proof
In the induced state chart $`\widehat\varphi`, the tangent vectors
$`\dot\ell_\gamma(t)` and $`\Gamma(\ell_\gamma(t))` have respective
coordinate components


$$`\begin{aligned}
d\widehat\varphi_{\ell_\gamma(t)}[\dot\ell_\gamma(t)]
 &=\bigl(1,(\dot\xi(t),\ddot\xi(t))\bigr),\\
d\widehat\varphi_{\ell_\gamma(t)}[\Gamma(\ell_\gamma(t))]
 &=\bigl(1,(\dot\xi(t),a_\varphi\bigl((t,(\xi(t),\dot\xi(t)))\bigr))\bigr).
\end{aligned}`


The first expression is the derivative of
$`\widehat\varphi(\ell_\gamma(t))=(t,(\xi(t),\dot\xi(t)))`;
the second follows from Proposition [2.13](/chapter-2/#paper-2-13).
Their time and configuration components agree. Equality of their velocity
components is exactly the displayed second-order equation in the statement.
Since a chart identifies tangent vectors uniquely, this condition for all
$`t\in I` is equivalent to the motion equation.
:::

:::aocm_block "Remark" "" "" ""
The equation in Proposition [2.16](/chapter-2/#paper-2-16) is the usual second-order ODE.
The geometric formulation adds the requirement that different charts
describe the same evolution. A nonlinear change of position coordinates
also changes the acceleration by a term involving velocity
(Proposition [A.1](/chapter-a/#paper-A-1)). Thus unequal coordinate
accelerations need not describe different physical motions.
:::

::::aocm_block "Example" "" "Coordinate covariance: one motion in two coordinates" "paper-2-ex1"
On $`Q=\mathbb R` and $`D=\mathbb R\times TQ`, use the global charts
$`\varphi(q)=q` and $`\psi(q)=e^q`, with images $`\mathbb R` and
$`(0,\infty)`, respectively.
For a nonempty open interval $`I\subseteq\mathbb R` and a configuration
history $`\gamma:I\to Q`, put $`\xi:=\varphi\circ\gamma` and
$`\zeta:=\psi\circ\gamma=e^\xi`. Then


$$`\dot\zeta=\zeta\dot\xi,\qquad
\ddot\zeta=\zeta(\dot\xi)^2+\zeta\ddot\xi.`


The law $`\ddot\xi=0` therefore becomes
$`\ddot\zeta=(\dot\zeta)^2/\zeta`.
The history $`\gamma(t)=t` on $`\mathbb R` has
$`\xi(t)=t` and $`\zeta(t)=e^t`,
giving _one motion in two coordinates_. The different coordinate
accelerations describe the same history.

:::aocm_links
[Paper, p. 17](/../output/pdf/aocm.pdf#page=17) · {bpref "lean:AOCM.IntervalCoordinates.exponential_chart_smooth"}[`IntervalCoordinates.exponential_chart_smooth`] · {bpref "lean:AOCM.IntervalCoordinates.exponential_velocity"}[`IntervalCoordinates.exponential_velocity`] · {bpref "lean:AOCM.IntervalCoordinates.exponential_acceleration"}[`IntervalCoordinates.exponential_acceleration`] · {bpref "lean:AOCM.IntervalCoordinates.exponential_free_iff"}[`IntervalCoordinates.exponential_free_iff`] · {bpref "lean:AOCM.IntervalCoordinates.identity_acceleration"}[`IntervalCoordinates.identity_acceleration`] · {bpref "lean:AOCM.IntervalCoordinates.identity_exponential_acceleration"}[`IntervalCoordinates.identity_exponential_acceleration`]
:::
::::

# Evolution realizations
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "2.17" "Evolution realization" "paper-2-17"
Let $`S` be a state manifold, $`D\subseteq\mathbb R\times S` an evolution
domain, and $`\mathscr E=(S,D,\Gamma)` an evolution model.
For each nonempty open interval $`I\subseteq\mathbb R`, let $`M_I` be a set
and let $`\ell_I:M_I\to C^1(I,D)` be injective, with
$`\tau_D(\ell_I(h)(t))=t` for all $`h\in M_I` and $`t\in I`.
Put $`M:=(M_I)_I` and $`\ell:=(\ell_I)_I`.
The model $`\mathscr E` is an _evolution realization of $`M`
through $`\ell`_, written $`\mathscr E\mathrel{⤇}_{\ell}M`, if and only if


$$`\forall I\subseteq\mathbb R\text{ nonempty open interval},\qquad
\ell_I(M_I)=\operatorname{Mot}_{\mathscr E}(I).`



:::aocm_links
[Paper, p. 17](/../output/pdf/aocm.pdf#page=17) · {bpref "lean:AOCM.MotionSpecification.Realizes"}[`MotionSpecification.Realizes`] · {bpref "lean:AOCM.EvolutionModel.Realizes"}[`EvolutionModel.Realizes`] · {bpref "lean:AOCM.MotionSpecification.RealizedBy"}[`MotionSpecification.RealizedBy`] · {bpref "lean:AOCM.RealizationRelation"}[`RealizationRelation`]
:::
::::

::::aocm_block "Proposition" "2.18" "Evolution realization: exact motion correspondence" "paper-2-18"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model.
For each nonempty open interval $`I\subseteq\mathbb R`, let $`M_I` be a set
and $`\ell_I:M_I\to C^1(I,D)` an injective map satisfying


$$`\forall h\in M_I\ \forall t\in I,\qquad
\tau_D(\ell_I(h)(t))=t.`


Put $`M:=(M_I)_I` and $`\ell:=(\ell_I)_I`.
Then $`\mathscr E\mathrel{⤇}_\ell M` if and only if, for every nonempty
open interval $`I\subseteq\mathbb R`, the corestriction


$$`\ell_I:M_I\longrightarrow\operatorname{Mot}_{\mathscr E}(I)`


is a well-defined bijection.

:::aocm_links
[Paper, p. 17](/../output/pdf/aocm.pdf#page=17) · {bpref "lean:AOCM.MotionSpecification.Realizes.existsUnique_history"}[`MotionSpecification.Realizes.existsUnique_history`] · {bpref "lean:AOCM.MotionSpecification.Realizes.motionEquiv_bijective"}[`MotionSpecification.Realizes.motionEquiv_bijective`] · {bpref "lean:AOCM.MotionSpecification.Realizes.motionEquiv_curve"}[`MotionSpecification.Realizes.motionEquiv_curve`] · {bpref "lean:AOCM.EvolutionModel.Realizes.motionEquiv_curve"}[`EvolutionModel.Realizes.motionEquiv_curve`] · {bpref "lean:AOCM.EvolutionModel.Realizes.existsUnique_history"}[`EvolutionModel.Realizes.existsUnique_history`]
:::
::::

:::aocm_proof
For every $`I`, the equality
$`\ell_I(M_I)=\operatorname{Mot}_{\mathscr E}(I)` states that
$`\ell_I` takes values in the displayed codomain and is surjective
onto it. Injectivity is assumed.
:::

::::aocm_block "Proposition" "2.19" "Evolution realization: motion criterion" "paper-2-19"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model.
For each nonempty open interval $`J\subseteq\mathbb R`, let $`M_J` be a set
and $`\ell_J:M_J\to C^1(J,D)` an injective map satisfying
$`\tau_D(\ell_J(h)(t))=t` for $`h\in M_J`, $`t\in J`.
Assume $`\mathscr E\mathrel{⤇}_\ell M`, where
$`M:=(M_J)_J` and $`\ell:=(\ell_J)_J`.
Let $`I\subseteq\mathbb R` be a nonempty open interval,
$`H_I\supseteq M_I` a set, and
$`\widetilde\ell_I:H_I\to C^1(I,D)` an injective map with
$`\widetilde\ell_I|_{M_I}=\ell_I`. Then


$$`\forall h\in H_I,\qquad
h\in M_I\quad\Longleftrightarrow\quad
\widetilde\ell_I(h)\in\operatorname{Mot}_{\mathscr E}(I).`



:::aocm_links
[Paper, p. 17](/../output/pdf/aocm.pdf#page=17) · {bpref "lean:AOCM.MotionSpecification.Realizes.ofMotionEquiv"}[`MotionSpecification.Realizes.ofMotionEquiv`] · {bpref "lean:AOCM.MotionSpecification.Realizes.isMotion_iff_exists_lift"}[`MotionSpecification.Realizes.isMotion_iff_exists_lift`]
:::
::::

:::aocm_proof
The forward implication follows from
$`\widetilde\ell_I(M_I)=\ell_I(M_I)=\operatorname{Mot}_{\mathscr E}(I)`.
For the reverse implication, choose $`m\in M_I` with
$`\ell_I(m)=\widetilde\ell_I(h)`. Then
$`\widetilde\ell_I(m)=\widetilde\ell_I(h)`, so injectivity gives $`m=h`.
:::

:::aocm_block "Remark" "" "" ""
Realization compares native motions with evolution motions through
the prescribed lift. Every native motion must satisfy the evolution
equation, and every evolution motion must be the prescribed lift of a native motion.
An arbitrary bijection between the two sets does not establish this
correspondence.
:::

::::aocm_block "Proposition" "2.20" "All local motions determine the law" "paper-2-20"
Let $`\mathscr E_i=(S,D,\Gamma_i)`, $`i=1,2`, be evolution models
on the same state manifold and evolution domain. Then


$$`\Gamma_1=\Gamma_2
\quad\Longleftrightarrow\quad
\forall I\subseteq\mathbb R\text{ nonempty open interval},\quad
\operatorname{Mot}_{\mathscr E_1}(I)=\operatorname{Mot}_{\mathscr E_2}(I).`



:::aocm_links
[Paper, p. 18](/../output/pdf/aocm.pdf#page=18) · {bpref "lean:AOCM.EvolutionField.eq_iff_same_motions"}[`EvolutionField.eq_iff_same_motions`]
:::
::::

:::aocm_proof
Equality of fields gives equality of the defining motion equations.
Conversely, fix $`z=(t_0,s_0)\in D`. By local existence and the clock identity,
there is an evolution motion
$`\eta` of $`\mathscr E_1` through $`z`.
By hypothesis it is also a motion of $`\mathscr E_2`. Thus
$`\Gamma_1(z)=\dot\eta(t_0)=\Gamma_2(z)`.
:::

::::aocm_block "Proposition" "2.21" "Evolution realization: uniqueness of the field" "paper-2-21"
Let $`\mathscr E_i=(S,D,\Gamma_i)`, $`i=1,2`, be evolution models.
For each nonempty open interval $`I\subseteq\mathbb R`, let $`M_I` be a set
and $`\ell_I:M_I\to C^1(I,D)` an injective map satisfying
$`\tau_D(\ell_I(h)(t))=t` for $`h\in M_I`, $`t\in I`.
Put $`M:=(M_I)_I` and $`\ell:=(\ell_I)_I`. Then


$$`\mathscr E_1\mathrel{⤇}_\ell M\ \land\ \mathscr E_2\mathrel{⤇}_\ell M
\quad\Longrightarrow\quad \Gamma_1=\Gamma_2.`



:::aocm_links
[Paper, p. 18](/../output/pdf/aocm.pdf#page=18) · {bpref "lean:AOCM.MotionSpecification.Realizes.field_unique"}[`MotionSpecification.Realizes.field_unique`]
:::
::::

:::aocm_proof
For every interval, Proposition [2.18](/chapter-2/#paper-2-18)
identifies both evolution-motion families with the same lifted native
family. Proposition [2.20](/chapter-2/#paper-2-20) gives equality of fields.
:::
