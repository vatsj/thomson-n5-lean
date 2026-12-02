import ThomsonN5.LocalMin
import ThomsonN5.LocalWindow

/-! The sup-norm local statement in the form the cap glue consumes (N = 7:
`TwoRegime.localMinAt_tiny`, line 9114): at radius `1/30000` as for N = 7, and at the wider radius
`1/2500`, which is the one the glue uses (Gram window `τ ≤ 1/16250`). -/

namespace ThomsonN5

theorem TwoRegime.localMinAt_tiny : TwoRegime.LocalMinAt (1 / 30000) :=
  fun _ hz h => Reg.tri_local_min_sup hz h

theorem TwoRegime.localMinAt_wide : TwoRegime.LocalMinAt (1 / 2500) :=
  fun _ hz h => Reg.tri_local_min_sup_wide hz h

end ThomsonN5
