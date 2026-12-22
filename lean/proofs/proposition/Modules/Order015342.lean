import ExchangeCertificates

namespace ZhanLongest

def order015342 : OrderCertificate 6 4 where
  blue := [0, 1, 5, 3, 4, 2]
  groups := ![0, 2, 3, 1, 3, 2, 0, 2, 3, 1, 3, 2]
  sides := fun i => decide (6 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 2, 4, 3, 5], [0, 1, 10, 3, 8, 5]⟩,
    ⟨[0, 1, 5, 4, 3, 2], [0, 7, 4, 3, 2, 11]⟩,
    ⟨[0, 1, 5, 3, 4, 2], [0, 7, 8, 3, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 9, 4, 5]⟩,
    ⟨[0, 1, 2, 4, 3, 5], [0, 1, 10, 9, 8, 5]⟩,
    ⟨[0, 1, 5, 4, 3, 2], [0, 7, 4, 9, 2, 11]⟩,
    ⟨[0, 1, 5, 3, 4, 2], [0, 7, 8, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 2, 4, 3, 5], [6, 1, 10, 3, 8, 5]⟩,
    ⟨[0, 1, 5, 4, 3, 2], [6, 7, 4, 3, 2, 11]⟩,
    ⟨[0, 1, 5, 3, 4, 2], [6, 7, 8, 3, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 9, 4, 5]⟩,
    ⟨[0, 1, 2, 4, 3, 5], [6, 1, 10, 9, 8, 5]⟩,
    ⟨[0, 1, 5, 4, 3, 2], [6, 7, 4, 9, 2, 11]⟩,
    ⟨[0, 1, 5, 3, 4, 2], [6, 7, 8, 9, 10, 11]⟩]
  paths := []
  split := none

theorem order015342_tours : order015342.ToursValid := by decide +kernel

theorem order015342_ordinary : order015342.OrdinaryValid := by decide +kernel

theorem order015342_split : order015342.SplitValid := by decide +kernel

end ZhanLongest
