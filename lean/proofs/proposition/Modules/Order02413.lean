import ExchangeCertificates

namespace ZhanLongest

def order02413 : OrderCertificate 5 1 where
  blue := [0, 2, 4, 1, 3]
  groups := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  sides := fun i => decide (5 ≤ i.val)
  tours := [⟨[0, 1, 2, 3, 4], [0, 1, 2, 3, 4]⟩,
    ⟨[0, 2, 4, 1, 3], [5, 6, 7, 8, 9]⟩]
  paths := [⟨[0, 1, 4, 2, 3], [1, 2, 0, 3, 4]⟩, ⟨[0, 1, 4, 2, 3], [2, 1, 3, 0, 4]⟩, ⟨[0, 2, 1, 3, 4], [1, 4, 0, 3, 2]⟩, ⟨[0, 2, 3, 4, 1], [2, 4, 0, 1, 3]⟩, ⟨[1, 0, 3, 4, 2], [3, 1, 2, 0, 4]⟩]
  split := none

theorem order02413_tours : order02413.ToursValid := by decide +kernel

theorem order02413_ordinary : order02413.OrdinaryValid := by decide +kernel

theorem order02413_split : order02413.SplitValid := by decide +kernel

end ZhanLongest
