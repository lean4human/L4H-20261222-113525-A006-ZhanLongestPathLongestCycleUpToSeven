import CertCases

namespace ZhanLongest
theorem cover5_1 : ∀ σ : Equiv.Perm (Fin 4),
    covered5 (Equiv.Perm.decomposeFin.symm (1,σ)) := by decide +kernel
end ZhanLongest
