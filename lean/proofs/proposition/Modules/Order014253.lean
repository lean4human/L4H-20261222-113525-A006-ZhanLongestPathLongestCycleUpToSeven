import ExchangeCertificates

namespace ZhanLongest

def order014253 : OrderCertificate 6 2 where
  blue := [0, 1, 4, 2, 5, 3]
  groups := ![0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]
  sides := fun i => decide (6 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 4, 2, 5, 3], [0, 7, 8, 9, 10, 11]⟩,
    ⟨[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 1, 4, 2, 5, 3], [6, 7, 8, 9, 10, 11]⟩]
  paths := [⟨[0, 1, 2, 3, 5, 4], [1, 0, 3, 4, 2, 5]⟩, ⟨[0, 1, 2, 5, 3, 4], [2, 3, 0, 1, 4, 5]⟩, ⟨[0, 1, 2, 5, 3, 4], [3, 2, 4, 1, 0, 5]⟩, ⟨[1, 0, 3, 2, 4, 5], [2, 5, 0, 1, 4, 3]⟩, ⟨[1, 0, 3, 4, 5, 2], [3, 5, 0, 1, 2, 4]⟩, ⟨[1, 0, 5, 2, 4, 3], [0, 1, 4, 5, 3, 2]⟩, ⟨[3, 0, 1, 2, 4, 5], [2, 3, 5, 0, 1, 4]⟩]
  split := none

theorem order014253_tours : order014253.ToursValid := by decide +kernel

theorem order014253_ordinary : order014253.OrdinaryValid := by decide +kernel

theorem order014253_split : order014253.SplitValid := by decide +kernel

end ZhanLongest
