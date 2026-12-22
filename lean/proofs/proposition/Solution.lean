-- trureturing-ref: 64b01fb56918c5302cc4a3881f371baffdc3d810
import Target
import FinalAssembly

open ZhanLongest

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G k hk hk' hconn a b v P C hp hc
  by_contra! h
  have ht := two_common_of_kconnected hk hconn hp hc
  obtain ⟨σ,X,hX⟩ := original_geometry hk hconn hp hc h
  exact finite_geometry_contradiction hX ht (by omega)
