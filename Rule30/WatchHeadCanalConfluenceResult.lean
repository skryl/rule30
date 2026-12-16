import Rule30.WatchHeadCanalConfluenceContacts

import Rule30.WatchHeadCanalConfluenceQueue
import Rule30.WatchHeadCanalConfluenceDetector
import Rule30.WatchHeadCanalConfluenceCheck8

/-! The all-time detector result. In the unedited circuit its
data bit is the AND of the two input records. Even under arbitrary
replacement of the regenerated contacts, its meaning is the NOR
of the actual contact values. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence

theorem verified (c : Trial) : c.Verified := by
  rcases c with ⟨a,b,u,v,w⟩
  cases a <;> cases b <;> cases u <;> cases v <;> cases w
  · exact checked00000
  · exact checked00001
  · exact checked00010
  · exact checked00011
  · exact checked00100
  · exact checked00101
  · exact checked00110
  · exact checked00111
  · exact checked01000
  · exact checked01001
  · exact checked01010
  · exact checked01011
  · exact checked01100
  · exact checked01101
  · exact checked01110
  · exact checked01111
  · exact checked10000
  · exact checked10001
  · exact checked10010
  · exact checked10011
  · exact checked10100
  · exact checked10101
  · exact checked10110
  · exact checked10111
  · exact checked11000
  · exact checked11001
  · exact checked11010
  · exact checked11011
  · exact checked11100
  · exact checked11101
  · exact checked11110
  · exact checked11111

theorem joint (c : Trial) (r : Bool) (t : Nat) :
    let x := c.history c.f
    (reply r).fires (c.history t) ↔
      t=12279 ∧ r=(!(x ↑c.right || x ↑c.left)) := by
  dsimp only
  rw [c.contacts.1,c.contacts.2]
  exact c.reports (verified c) r t

theorem west (c : Trial) :
    let x := c.history c.f
    c.history 12279 1149=(!(x ↑c.right || x ↑c.left)) ∧
    c.history 12280 1148=(x ↑c.right || x ↑c.left) := by
  dsimp only
  rw [c.contacts.1,c.contacts.2]
  simpa only [Trial.answer,Bool.not_not] using c.westbound (verified c)

theorem plain (a b r : Bool) (t : Nat) :
    (reply r).fires (run (board a b) t) ↔ t=12279 ∧ r=(a && b) := by
  let c := Trial.mk a b false false false
  have h : c.answer=(a && b) := by cases a <;> cases b <;> rfl
  rw [←ordinary]
  exact (c.reports (verified c) _ _).trans (by rw [h])

theorem eventually (a b r : Bool) :
    (reply r).eventually (board a b) ↔ r=(a && b) := by
  constructor
  · rintro ⟨t,h⟩
    exact ((plain a b r t).mp h).2
  intro h
  exact ⟨12279,(plain a b r _).mpr ⟨rfl,h⟩⟩

theorem cross (u : Bool) :
    let c := Trial.mk true false u false false
    c.history c.e ↑c.first=u ∧
    c.history c.f ↑c.right=u ∧ c.history c.f ↑c.left=(!u) := by
  let c := Trial.mk true false u false false
  dsimp only
  rw [c.values.1,c.contacts.1,c.contacts.2]
  cases u <;> exact ⟨rfl,rfl,rfl⟩

theorem complete (a b u i j : Bool) :
    ∃v w,let c := Trial.mk a b u v w
         c.history c.f ↑c.right=i ∧ c.history c.f ↑c.left=j ∧
         (∀r t,(reply r).fires (c.history t) ↔ t=12279 ∧ r=(!(i || j))) := by
  let c := Trial.mk a b u ((!a ^^ u) ^^ i) ((!b && !(a && u)) ^^ j)
  have cancel (s d : Bool) : (s ^^ (s ^^ d))=d := by cases s <;> cases d <;> rfl
  have p : c.A=i := cancel (!a ^^ u) i
  have q : c.B=j := cancel (!b && !(a && u)) j
  refine ⟨c.v,c.w,c.contacts.1.trans p,c.contacts.2.trans q,?_⟩
  intro r t
  exact (c.reports (verified c) r t).trans (by rw [Trial.answer,p,q])

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
