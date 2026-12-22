import CertCases

namespace ZhanLongest
theorem cover5_2 : ∀ σ : Equiv.Perm (Fin 4),
    covered5 (Equiv.Perm.decomposeFin.symm (2,σ)) := by decide +kernel
end ZhanLongest
