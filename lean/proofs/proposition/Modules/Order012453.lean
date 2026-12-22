import ExchangeCertificates

namespace ZhanLongest

def order012453 : OrderCertificate 6 4 where
  blue := [0, 1, 2, 4, 5, 3]
  groups := ![0, 1, 3, 3, 2, 3, 0, 1, 3, 2, 3, 3]
  sides := fun i => decide (6 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 2, 4, 5, 3], [0, 1, 8, 4, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 9, 5]⟩,
    ⟨[0, 1, 2, 4, 5, 3], [0, 1, 8, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [0, 7, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 2, 4, 5, 3], [0, 7, 8, 4, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [0, 7, 2, 3, 9, 5]⟩,
    ⟨[0, 1, 2, 4, 5, 3], [0, 7, 8, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 2, 4, 5, 3], [6, 1, 8, 4, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 9, 5]⟩,
    ⟨[0, 1, 2, 4, 5, 3], [6, 1, 8, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 7, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 2, 4, 5, 3], [6, 7, 8, 4, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 7, 2, 3, 9, 5]⟩,
    ⟨[0, 1, 2, 4, 5, 3], [6, 7, 8, 9, 10, 11]⟩]
  paths := [⟨[0, 1, 2, 3, 5, 4], [2, 1, 0, 3, 4, 5]⟩]
  split := none

theorem order012453_tours : order012453.ToursValid := by decide +kernel

theorem order012453_ordinary : order012453.OrdinaryValid := by decide +kernel

theorem order012453_split : order012453.SplitValid := by decide +kernel

end ZhanLongest
