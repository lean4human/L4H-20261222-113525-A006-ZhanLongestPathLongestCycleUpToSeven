import CertCases

namespace ZhanLongest
theorem cover6_1_0 : ∀ σ : Equiv.Perm (Fin 4),
    covered6 (Equiv.Perm.decomposeFin.symm (1,Equiv.Perm.decomposeFin.symm (0,σ))) := by decide +kernel
theorem cover6_1_1 : ∀ σ : Equiv.Perm (Fin 4),
    covered6 (Equiv.Perm.decomposeFin.symm (1,Equiv.Perm.decomposeFin.symm (1,σ))) := by decide +kernel
theorem cover6_1_2 : ∀ σ : Equiv.Perm (Fin 4),
    covered6 (Equiv.Perm.decomposeFin.symm (1,Equiv.Perm.decomposeFin.symm (2,σ))) := by decide +kernel
theorem cover6_1_3 : ∀ σ : Equiv.Perm (Fin 4),
    covered6 (Equiv.Perm.decomposeFin.symm (1,Equiv.Perm.decomposeFin.symm (3,σ))) := by decide +kernel
theorem cover6_1_4 : ∀ σ : Equiv.Perm (Fin 4),
    covered6 (Equiv.Perm.decomposeFin.symm (1,Equiv.Perm.decomposeFin.symm (4,σ))) := by decide +kernel
end ZhanLongest
