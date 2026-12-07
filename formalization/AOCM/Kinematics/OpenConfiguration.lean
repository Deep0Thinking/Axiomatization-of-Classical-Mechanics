/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.Configuration

/-!
# Admitted open configuration manifolds

Nonempty open sets inherit the configuration manifold structure. This lets
local mechanical quantities remain defined on their actual domains.
-/

@[expose] public section

noncomputable section

namespace AOCM.ConfigurationManifold

/-- Restrict a configuration manifold to a nonempty open set, using inherited charts. -/
abbrev openRestriction (Q : ConfigurationManifold) (O : TopologicalSpace.Opens Q.Carrier)
    (hne : (O : Set Q.Carrier).Nonempty) : ConfigurationManifold where
  dim := Q.dim
  Carrier := O
  topology := inferInstance
  chartedSpace := inferInstance
  smooth := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  nonempty := hne.to_subtype

end AOCM.ConfigurationManifold
