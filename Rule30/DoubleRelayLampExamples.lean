import Rule30.DoubleRelayLampBook
import Rule30.DoubleRelayRenewColumn

/-! The same reader applies to three distinct finite lifetimes, a productive
cycle, and arbitrary pair-selected refill words after an older tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Badge.Cycle

theorem cycleCode (x : State) :
    (compile book.program 0 3 Badge.Cycle.parse).row (Badge.Cycle.word 0 x)=Book.row book x := by
  have a : Badge.Cycle.parse (book.word 0 x)=x := by decide +revert +kernel
  exact Book.compiled book x Badge.Cycle.period Badge.Cycle.parse a

theorem durationTest (x : State) (t : Nat) :
    bell (Book.probe book x) t ↔
      ∃ j,0<j ∧ t=6566*j+1702 ∧ ∃ n,life x=some n ∧ n≤j/3 := by
  simp only [Book.signal,←Book.drained,Badge.Cycle.empty]

theorem productive (t : Nat) : ¬bell (Book.probe book 1) t := by simp [durationTest,life]

theorem lifetime (x : State) (l : x≠0) (i : Nat) :
    let t := 19698*i+1702
    (bell (Book.probe book x) t ∧ ∀ u,u<t → ¬bell (Book.probe book x) u) ↔ life x=some i := by
  have a : ∀ n,life x=some n → 0<n := by
    intro n h
    have d : x≠1 := by intro e;rw [e] at h;cases h
    rw [life,if_neg d,Option.some.injEq] at h
    rw [←h]
    exact (show ∀ y : State,y≠0 → y≠1 → 0<Badge.Cycle.duration y by decide +kernel) _ l d
  simp only [durationTest]
  constructor
  · rintro ⟨⟨j,_,e,n,u,v⟩,w⟩
    have z := a n u
    have b : ¬n<i := by
      intro lt
      exact w _ (by omega : 6566*(3*n)+1702<_) ⟨_,by omega,rfl,n,u,by omega⟩
    rwa [show i=n by omega]
  intro e
  have u := a i e
  refine ⟨⟨3*i,by omega,by omega,i,e,by omega⟩,?_⟩
  rintro t r ⟨j,_,p,n,b,h⟩
  rw [e,Option.some.injEq] at b
  omega

namespace Refill
open Admission Fresh Renew

variable (s : Supply) (f : Renew.Route) (z : Bits)

theorem compiled :
    (compile (Renew.book s f).program (phases s.later) (phases s.later) Fresh.parse).row
        (Fresh.start s.initial z)=Book.row (Renew.book s f) (pack z) := by
  rw [←Renew.firstWord s f z]
  exact Book.compiled _ _ (Renew.repeats s f) _ (by rw [Renew.firstWord];rfl)

theorem heads (b : Bool) (t : Nat) :
    head b (Book.probe (Renew.book s f) (pack z)) t ↔
      ∃ i,t=date i ∧ (Renew.source s f z i).tape.head?=some b := by
  simp only [Book.heads,Renew.faithful]

theorem alarm (t : Nat) :
    bell (Book.probe (Renew.book s f) (pack z)) t ↔
      ∃ j,0<j ∧ t=6566*j+1702 ∧ spin f z (j/3/phases s.later)=none := by
  rw [Book.signal]
  apply exists_congr
  intro j
  have a := Renew.empty s f z (j/3/phases s.later) (j/3%phases s.later)
    (Nat.mod_lt _ (Dial.pos s))
  rw [Nat.div_add_mod] at a
  rw [Renew.faithful,a]

end Refill

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
