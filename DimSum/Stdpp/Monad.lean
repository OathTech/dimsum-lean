/-
Adapted from std++ at 4bfcd9aa (base.v 1253–1269).
Copyright: std++ developers and contributors. See third_party/stdpp/LICENSE.
-/
module

public import Iris.Std.RocqPorting

/-! The compiler result has sort `max e (r + 1)` for an error in `Sort e`.
When `e` is unknown it need not be a successor. These three operations
work uniformly with the empty proposition and with data as errors. -/

@[expose] public section

namespace DimSum.Stdpp

universe u v

@[rocq_alias stdpp.base.MRet]
class MRet (M : Type u → Sort v) where
  mret {A} : A → M A

attribute [rocq_alias stdpp.base.mret] MRet.mret

@[rocq_alias stdpp.base.MBind]
class MBind (M : Type u → Sort v) where
  mbind {A B} : (A → M B) → M A → M B

attribute [rocq_alias stdpp.base.mbind] MBind.mbind

@[rocq_alias stdpp.base.FMap]
class FMap (M : Type u → Sort v) where
  fmap {A B} : (A → B) → M A → M B

attribute [rocq_alias stdpp.base.fmap] FMap.fmap

end DimSum.Stdpp
