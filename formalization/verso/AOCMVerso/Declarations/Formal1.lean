import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "1. States, Configurations, and Histories" =>
%%%
tag := "formal-1"
number := false
%%%

:::group "section-1"
States, Configurations, and Histories
:::

:::definition "lean:AOCM.StateManifold" (lean := "AOCM.StateManifold") (autoDeps := true) (parent := "section-1")
`AOCM.StateManifold`

Paper: [Definition 1.1 (State manifold)](/chapter-1/#paper-1-1).
:::

:::definition "lean:AOCM.StateDomain" (lean := "AOCM.StateDomain") (autoDeps := true) (parent := "section-1")
`AOCM.StateDomain`

Paper: [Definition 1.2 (Evolution domain)](/chapter-1/#paper-1-2).
:::

:::definition "lean:AOCM.StateDomain.time" (lean := "AOCM.StateDomain.time") (autoDeps := true) (parent := "section-1")
`AOCM.StateDomain.time`

Paper: [Definition 1.3 (Time projection)](/chapter-1/#paper-1-3).
:::

:::theorem "lean:AOCM.StateDomain.time_smooth" (lean := "AOCM.StateDomain.time_smooth") (autoDeps := true) (parent := "section-1")
`AOCM.StateDomain.time_smooth`

Paper: [Definition 1.3 (Time projection)](/chapter-1/#paper-1-3).
:::

:::definition "lean:AOCM.ConfigurationManifold" (lean := "AOCM.ConfigurationManifold") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationManifold`

Paper: [Definition 1.4 (Configuration manifold)](/chapter-1/#paper-1-4), [Definition 11.2 (Configuration degrees of freedom)](/chapter-11/#paper-11-2).
:::

:::definition "lean:AOCM.ConfigurationManifold.Configuration" (lean := "AOCM.ConfigurationManifold.Configuration") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationManifold.Configuration`

Paper: [Definition 1.5 (Configuration)](/chapter-1/#paper-1-5).
:::

:::definition "lean:AOCM.ConfigurationManifold.Velocity" (lean := "AOCM.ConfigurationManifold.Velocity") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationManifold.Velocity`

Paper: [Definition 1.6 (Velocity)](/chapter-1/#paper-1-6).
:::

:::definition "lean:AOCM.ConfigurationManifold.KinematicState" (lean := "AOCM.ConfigurationManifold.KinematicState") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationManifold.KinematicState`

Paper: [Definition 1.7 (Kinematic state)](/chapter-1/#paper-1-7).
:::

:::theorem "lean:AOCM.Pendulum.tangent_representation" (lean := "AOCM.Pendulum.tangent_representation") (autoDeps := true) (parent := "section-1")
`AOCM.Pendulum.tangent_representation`

Paper: [Example (Velocities on a circle)](/chapter-1/#paper-1-ex1).
:::

:::theorem "lean:AOCM.Pendulum.tangent_representation_injective" (lean := "AOCM.Pendulum.tangent_representation_injective") (autoDeps := true) (parent := "section-1")
`AOCM.Pendulum.tangent_representation_injective`

Paper: [Example (Velocities on a circle)](/chapter-1/#paper-1-ex1).
:::

:::theorem "lean:AOCM.Pendulum.inclusion_embedding" (lean := "AOCM.Pendulum.inclusion_embedding") (autoDeps := true) (parent := "section-1")
`AOCM.Pendulum.inclusion_embedding`

Paper: [Example (Velocities on a circle)](/chapter-1/#paper-1-ex1).
:::

:::theorem "lean:AOCM.SphereGeometry.unit_sphere_inclusion_embedding" (lean := "AOCM.SphereGeometry.unit_sphere_inclusion_embedding") (autoDeps := true) (parent := "section-1")
`AOCM.SphereGeometry.unit_sphere_inclusion_embedding`

Paper: [Example (Velocities on a circle)](/chapter-1/#paper-1-ex1).
:::

:::theorem "lean:AOCM.Pendulum.state_representation" (lean := "AOCM.Pendulum.state_representation") (autoDeps := true) (parent := "section-1")
`AOCM.Pendulum.state_representation`

Paper: [Example (States on a circle)](/chapter-1/#paper-1-ex2).
:::

:::definition "lean:AOCM.ConfigurationManifold.EvolutionSpace" (lean := "AOCM.ConfigurationManifold.EvolutionSpace") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationManifold.EvolutionSpace`

Paper: [Definition 1.8 (Kinematic evolution space)](/chapter-1/#paper-1-8).
:::

:::definition "lean:AOCM.ConfigurationManifold.state" (lean := "AOCM.ConfigurationManifold.state") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationManifold.state`

Paper: [Definition 1.9 (Kinematic evolution state)](/chapter-1/#paper-1-9).
:::

:::definition "lean:AOCM.EvolutionDomain.configuration" (lean := "AOCM.EvolutionDomain.configuration") (autoDeps := true) (parent := "section-1")
`AOCM.EvolutionDomain.configuration`

Paper: [Definition 1.10 (Configuration projection)](/chapter-1/#paper-1-10).
:::

:::definition "lean:AOCM.ConfigurationHistory" (lean := "AOCM.ConfigurationHistory") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationHistory`

Paper: [Definition 1.11 (Configuration history)](/chapter-1/#paper-1-11).
:::

:::definition "lean:AOCM.ConfigurationHistory.velocity" (lean := "AOCM.ConfigurationHistory.velocity") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationHistory.velocity`

Paper: [Definition 1.12 (Velocity along a history)](/chapter-1/#paper-1-12).
:::

:::definition "lean:AOCM.ConfigurationHistory.timeStateHistory" (lean := "AOCM.ConfigurationHistory.timeStateHistory") (autoDeps := true) (parent := "section-1")
`AOCM.ConfigurationHistory.timeStateHistory`

Paper: [Definition 1.13 (Time–state history)](/chapter-1/#paper-1-13).
:::

:::definition "lean:AOCM.AdmissibleHistory" (lean := "AOCM.AdmissibleHistory") (autoDeps := true) (parent := "section-1")
`AOCM.AdmissibleHistory`

Paper: [Definition 1.14 (Admissible history)](/chapter-1/#paper-1-14).
:::
