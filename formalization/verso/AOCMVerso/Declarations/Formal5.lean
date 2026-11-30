import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "5. Reference Structure and Identifiability" =>
%%%
tag := "formal-5"
number := false
%%%

:::group "section-5"
Reference Structure and Identifiability
:::

:::theorem "lean:AOCM.ReferenceExamples.one_history" (lean := "AOCM.ReferenceExamples.one_history") (autoDeps := true) (parent := "section-5")
`AOCM.ReferenceExamples.one_history`

Paper: [Example (One history does not determine the law)](/chapter-5/#paper-5-ex1).
:::

:::definition "lean:AOCM.MotionSpecification.DynamicallyEquivalent" (lean := "AOCM.MotionSpecification.DynamicallyEquivalent") (autoDeps := true) (parent := "section-5")
`AOCM.MotionSpecification.DynamicallyEquivalent`

Paper: [Definition 5.1 (Dynamical equivalence (fixed state space and clock))](/chapter-5/#paper-5-1).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.dynamicallyEquivalent_iff_field_eq" (lean := "AOCM.MotionSpecification.Realizes.dynamicallyEquivalent_iff_field_eq") (autoDeps := true) (parent := "section-5")
`AOCM.MotionSpecification.Realizes.dynamicallyEquivalent_iff_field_eq`

Paper: [Proposition 5.2 (Dynamical equivalence: common evolution)](/chapter-5/#paper-5-2).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.motionEquivTo_lift" (lean := "AOCM.MotionSpecification.Realizes.motionEquivTo_lift") (autoDeps := true) (parent := "section-5")
`AOCM.MotionSpecification.Realizes.motionEquivTo_lift`

Paper: [Proposition 5.3 (Dynamical equivalence: native-motion correspondence)](/chapter-5/#paper-5-3).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.motionEquivTo_unique" (lean := "AOCM.MotionSpecification.Realizes.motionEquivTo_unique") (autoDeps := true) (parent := "section-5")
`AOCM.MotionSpecification.Realizes.motionEquivTo_unique`

Paper: [Proposition 5.3 (Dynamical equivalence: native-motion correspondence)](/chapter-5/#paper-5-3).
:::

:::theorem "lean:AOCM.MassMetric.compensatedForce_apply" (lean := "AOCM.MassMetric.compensatedForce_apply") (autoDeps := true) (parent := "section-5")
`AOCM.MassMetric.compensatedForce_apply`

Paper: [Proposition 5.4 (Change of reference connection)](/chapter-5/#paper-5-4).
:::

:::theorem "lean:AOCM.MassMetric.change_reference" (lean := "AOCM.MassMetric.change_reference") (autoDeps := true) (parent := "section-5")
`AOCM.MassMetric.change_reference`

Paper: [Proposition 5.4 (Change of reference connection)](/chapter-5/#paper-5-4).
:::

:::theorem "lean:AOCM.MassMetric.common_scaling" (lean := "AOCM.MassMetric.common_scaling") (autoDeps := true) (parent := "section-5")
`AOCM.MassMetric.common_scaling`

Paper: [Proposition 5.5 (Common mass–force scaling)](/chapter-5/#paper-5-5).
:::

:::definition "lean:AOCM.ReferenceConnection.IsFreeHistory" (lean := "AOCM.ReferenceConnection.IsFreeHistory") (autoDeps := true) (parent := "section-5")
`AOCM.ReferenceConnection.IsFreeHistory`

Paper: [Definition 5.6 (Geodesic motion (affinely parametrized))](/chapter-5/#paper-5-6).
:::

:::theorem "lean:AOCM.NewtonianModel.unforced_iff" (lean := "AOCM.NewtonianModel.unforced_iff") (autoDeps := true) (parent := "section-5")
`AOCM.NewtonianModel.unforced_iff`

Paper: [Proposition 5.7 (Unforced motions)](/chapter-5/#paper-5-7).
:::

:::theorem "lean:AOCM.Cartesian.newton_first_law" (lean := "AOCM.Cartesian.newton_first_law") (autoDeps := true) (parent := "section-5")
`AOCM.Cartesian.newton_first_law`

Paper: [Proposition 5.8 (Newton's first law (Cartesian form))](/chapter-5/#paper-5-8).
:::

:::definition "lean:AOCM.Cartesian.Change" (lean := "AOCM.Cartesian.Change") (autoDeps := true) (parent := "section-5")
`AOCM.Cartesian.Change`

Paper: [Definition 5.9 (Cartesian change of description)](/chapter-5/#paper-5-9).
:::

:::definition "lean:AOCM.Cartesian.Change.apply" (lean := "AOCM.Cartesian.Change.apply") (autoDeps := true) (parent := "section-5")
`AOCM.Cartesian.Change.apply`

Paper: [Definition 5.9 (Cartesian change of description)](/chapter-5/#paper-5-9).
:::

:::definition "lean:AOCM.Cartesian.Change.IsInertial" (lean := "AOCM.Cartesian.Change.IsInertial") (autoDeps := true) (parent := "section-5")
`AOCM.Cartesian.Change.IsInertial`

Paper: [Definition 5.10 (Inertial Cartesian change)](/chapter-5/#paper-5-10).
:::

:::theorem "lean:AOCM.Cartesian.Change.inertial_iff_galilean" (lean := "AOCM.Cartesian.Change.inertial_iff_galilean") (autoDeps := true) (parent := "section-5")
`AOCM.Cartesian.Change.inertial_iff_galilean`

Paper: [Proposition 5.11 (Galilean transformations (fixed clock))](/chapter-5/#paper-5-11).
:::

:::theorem "lean:AOCM.ReferenceExamples.accelerating_frame" (lean := "AOCM.ReferenceExamples.accelerating_frame") (autoDeps := true) (parent := "section-5")
`AOCM.ReferenceExamples.accelerating_frame`

Paper: [Example (Fictitious force (uniformly accelerating frame))](/chapter-5/#paper-5-ex2).
:::

:::theorem "lean:AOCM.IntervalCoordinates.acceleration_sub" (lean := "AOCM.IntervalCoordinates.acceleration_sub") (autoDeps := true) (parent := "section-5")
`AOCM.IntervalCoordinates.acceleration_sub`

Paper: [Example (Fictitious force (uniformly accelerating frame))](/chapter-5/#paper-5-ex2).
:::

:::definition "lean:AOCM.GeneralizedForceLaw.IsVelocityIndependent" (lean := "AOCM.GeneralizedForceLaw.IsVelocityIndependent") (autoDeps := true) (parent := "section-5")
`AOCM.GeneralizedForceLaw.IsVelocityIndependent`

Paper: [Definition 5.12 (Velocity-independent force law)](/chapter-5/#paper-5-12).
:::

:::theorem "lean:AOCM.MassMetric.velocityIndependent_identification" (lean := "AOCM.MassMetric.velocityIndependent_identification") (autoDeps := true) (parent := "section-5")
`AOCM.MassMetric.velocityIndependent_identification`

Paper: [Proposition 5.13 (Identification with velocity-independent forces)](/chapter-5/#paper-5-13).
:::

:::theorem "lean:AOCM.ReferenceExamples.rest_histories" (lean := "AOCM.ReferenceExamples.rest_histories") (autoDeps := true) (parent := "section-5")
`AOCM.ReferenceExamples.rest_histories`

Paper: [Example (Rest histories do not identify the connection)](/chapter-5/#paper-5-ex3).
:::

:::theorem "lean:AOCM.Cartesian.exists_constant_coefficient_connection" (lean := "AOCM.Cartesian.exists_constant_coefficient_connection") (autoDeps := true) (parent := "section-5")
`AOCM.Cartesian.exists_constant_coefficient_connection`

Paper: [Example (Rest histories do not identify the connection)](/chapter-5/#paper-5-ex3).
:::
