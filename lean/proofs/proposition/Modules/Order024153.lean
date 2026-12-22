import ExchangeCertificates

namespace ZhanLongest

def order024153 : OrderCertificate 6 1 where
  blue := [0, 2, 4, 1, 5, 3]
  groups := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  sides := fun i => decide (6 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
    ⟨[0, 2, 4, 1, 5, 3], [6, 7, 8, 9, 10, 11]⟩]
  paths := [⟨[0, 1, 2, 3, 5, 4], [2, 0, 3, 4, 1, 5]⟩, ⟨[0, 1, 2, 4, 5, 3], [2, 3, 0, 5, 1, 4]⟩, ⟨[0, 1, 5, 3, 2, 4], [1, 2, 0, 3, 4, 5]⟩, ⟨[0, 1, 5, 3, 2, 4], [2, 1, 4, 3, 0, 5]⟩, ⟨[0, 1, 5, 3, 2, 4], [3, 4, 1, 2, 0, 5]⟩, ⟨[0, 2, 1, 5, 3, 4], [1, 4, 5, 0, 3, 2]⟩, ⟨[0, 2, 1, 5, 4, 3], [1, 4, 2, 3, 0, 5]⟩, ⟨[0, 2, 3, 4, 5, 1], [2, 4, 1, 0, 5, 3]⟩, ⟨[1, 0, 2, 3, 4, 5], [2, 4, 1, 5, 0, 3]⟩, ⟨[1, 0, 2, 4, 5, 3], [4, 1, 2, 3, 0, 5]⟩, ⟨[1, 0, 3, 5, 4, 2], [3, 4, 1, 2, 0, 5]⟩, ⟨[1, 0, 5, 3, 4, 2], [3, 0, 2, 1, 5, 4]⟩]
  split := none

theorem order024153_tours : order024153.ToursValid := by decide +kernel

theorem order024153_ordinary : order024153.OrdinaryValid := by decide +kernel

theorem order024153_split : order024153.SplitValid := by decide +kernel

end ZhanLongest
