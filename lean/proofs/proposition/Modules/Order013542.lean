import ExchangeCertificates

namespace ZhanLongest

def order013542 : OrderCertificate 6 3 where
  blue := [0, 1, 3, 5, 4, 2]
  groups := ![0, 2, 2, 2, 1, 2, 0, 2, 2, 1, 2, 2]
  sides := fun i => decide (6 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 3, 5, 4, 2], [0, 7, 8, 4, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 9, 5]⟩,
    ⟨[0, 1, 3, 5, 4, 2], [0, 7, 8, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 3, 5, 4, 2], [6, 7, 8, 4, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 9, 5]⟩,
    ⟨[0, 1, 3, 5, 4, 2], [6, 7, 8, 9, 10, 11]⟩]
  paths := [⟨[0, 1, 2, 3, 5, 4], [2, 0, 1, 3, 4, 5]⟩, ⟨[0, 1, 2, 4, 5, 3], [1, 0, 2, 3, 4, 5]⟩, ⟨[0, 1, 2, 4, 5, 3], [2, 3, 1, 0, 5, 4]⟩, ⟨[1, 0, 2, 3, 4, 5], [2, 4, 5, 0, 1, 3]⟩]
  split := none

theorem order013542_tours : order013542.ToursValid := by decide +kernel

theorem order013542_ordinary : order013542.OrdinaryValid := by decide +kernel

theorem order013542_split : order013542.SplitValid := by decide +kernel

end ZhanLongest
