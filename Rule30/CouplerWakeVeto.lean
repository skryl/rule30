import Rule30.CouplerWakeExamples

/-! Both sampling times occur on ordinary finite seeds. On a separate
comparison copy of the earlier release, changing just its contact bit
to high prevents every later report. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Wake

def seed (early : Bool) := if early then 0x1316 else 0xf316

def initial (early : Bool) := lay 0 11 (seed early)

def atThirty (early : Bool) := if early then 0x407822f3cd2 else 0x39f86947eaca

def veto := lay 0 41 0x407822f3cda

theorem prepared (early : Bool) : Ready (initial early) 0 := by
  refine ⟨lower 0 11 (seed early),?_⟩
  intro i hi
  rw [initial,upper]
  have u : ∀ a : Bool, ∀ j : Fin 8,
      (0x16:Nat).testBit j.val=(seed a).testBit j.val := by decide +kernel
  exact u early ⟨i,hi⟩

private def rings (p z : Nat) := !clock p && z.testBit 0

theorem arrival39 (early : Bool) : First (initial early) 0 39 := by
  have check : ∀ a : Bool, inspect rings 39 11 (seed a)=true := by decide +kernel
  obtain ⟨h,y,e,g⟩ := inspected (check early) 0
  rw [rings,Bool.and_eq_true,Bool.not_eq_true'] at e
  refine ⟨?_,fun i l => (h.1 _ l).2⟩
  rw [initial,g,hit,(lower 0 (11+39) y).current,top]
  exact e

theorem sample30 (early : Bool) :
    run (initial early) 30 = lay 0 41 (atThirty early) := by
  have check : ∀ a : Bool,
      inspect (fun _ z => z==atThirty a) 30 11 (seed a)=true := by decide +kernel
  obtain ⟨_,y,e,g⟩ := inspected (check early) 0
  rw [beq_iff_eq.mp e] at g
  exact g

theorem two_slots (early : Bool) : Contact (initial early) 0 (if early then 30 else 36) := by
  obtain ⟨i,h,d⟩ := (prepared early).date (arrival39 early)
  have r : run (initial early) 30 (0+4)=(!early) := by
    rw [sample30,show (0:Int)+4=0+1+↑(3:Nat) by omega,upper]
    cases early <;> decide
  cases early with
  | true =>
    have l : Low (initial true) 0 30 := ⟨by decide,r⟩
    have a : ¬30<i := fun u => h.2 30 u l
    rw [show i=30 by omega] at h
    exact h
  | false =>
    have a : i≠30 := by
      intro e
      have k := h.1.2
      rw [e,r] at k
      exact Bool.noConfusion k
    rw [show i=36 by omega] at h
    exact h

theorem veto_bit (j : Int) :
    veto j = if j=4 then true else run (initial true) 30 j := by
  rw [sample30]
  by_cases e : j=4
  · rw [e,if_pos rfl,show (4:Int)=0+1+↑(3:Nat) by omega,veto,upper]
    decide
  rw [if_neg e,veto,lay,lay]
  split
  · rfl
  rw [show 0x407822f3cda=atThirty true ^^^ 2^3 by decide,
    Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega)]
  simp

theorem veto_quiet : Off veto 0 := by
  have h : inspect sleeps 44 41 0x407822f3cda=true := by decide +kernel
  exact silent h 0

theorem quiet_control (early : Bool) : Off (lay 0 11 (seed early-256)) 0 := by
  have h : ∀ a : Bool, inspect sleeps 2 11 (seed a-256)=true := by decide +kernel
  exact silent (h early) 0

end Wake
end Rule30.Coupler
