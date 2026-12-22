import ExchangeCertificates

namespace ZhanLongest

def order01342 : OrderCertificate 5 3 where
  blue := [0, 1, 3, 4, 2]
  groups := ![0, 2, 2, 1, 2, 0, 2, 1, 2, 2]
  sides := fun i => decide (5 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4], [0, 1, 2, 3, 4]⟩,
    ⟨[0, 1, 3, 4, 2], [0, 6, 3, 8, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [0, 1, 2, 7, 4]⟩,
    ⟨[0, 1, 3, 4, 2], [0, 6, 7, 8, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [5, 1, 2, 3, 4]⟩,
    ⟨[0, 1, 3, 4, 2], [5, 6, 3, 8, 9]⟩,
    ⟨[0, 1, 2, 3, 4], [5, 1, 2, 7, 4]⟩,
    ⟨[0, 1, 3, 4, 2], [5, 6, 7, 8, 9]⟩]
  paths := [⟨[0, 1, 2, 4, 3], [1, 0, 2, 3, 4]⟩]
  split := none

theorem order01342_tours : order01342.ToursValid := by decide +kernel

theorem order01342_ordinary : order01342.OrdinaryValid := by decide +kernel

theorem order01342_split : order01342.SplitValid := by decide +kernel

end ZhanLongest
