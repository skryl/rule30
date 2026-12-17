import Rule30.BobbinContactMotion

/-! The raw AND at the edge of the detector is the only possible first arrival through this tick. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

theorem quiet (n t : Nat) : ¬alarm.fires (real n true true t) := by
  rw [real,reference]
  exact Crossing.quiet _ _

theorem prior (n : Nat) (a b : Bool) (h : t<arrival n) : ¬alarm.fires (real n a b t) := by
  by_cases l : t<ready n
  · have u : bit n t+7<0 := by unfold bit arrival;omega
    rw [Crossing.fires,east _ _ _ _ 0 u,east _ _ _ _ 1 (by omega),
      east _ _ _ _ 2 (by omega),←Crossing.fires]
    exact quiet _ _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have g : j<21 := by unfold arrival at h;omega
  have k (i : Nat) := window n a b j (21-j+i)
  have p (i : Nat) :
      real n a b (ready n+j) (↑i)=(walk (part a b) j).testBit (21-j+i) := by
    have v := k i
    rwa [show bit n (ready n+j)+↑(21-j+i:Nat)=↑i by unfold bit arrival;omega] at v
  rw [Crossing.fires]
  intro f
  exact early a b ⟨j,g⟩ ⟨(p 0).symm.trans f.1,(p 1).symm.trans f.2.1,(p 2).symm.trans f.2.2⟩

theorem arrived (n : Nat) (a b : Bool) :
    let z := real n a b (arrival n)
    z 0=(a && b) ∧ z 1=true ∧ z 2=true := by
  have h := window n a b 21
  rw [←arrival,show bit n (arrival n)=0 by unfold bit;omega] at h
  obtain ⟨f,g,u⟩ := last a b
  exact ⟨(h 0).trans f,(h 1).trans g,(h 2).trans u⟩

theorem decision (n : Nat) (a b : Bool) :
    (alarm.eventually (row n a b) ↔ (a && b)=false) ∧
    ((a && b)=false → reports (real n a b) (arrival n)) ∧
    ((a && b)=true → ∀ t,¬alarm.fires (real n a b t)) := by
  have low (h : (a && b)=false) : reports (real n a b) (arrival n) := by
    obtain ⟨d,e⟩ := arrived n a b
    exact ⟨(Crossing.fires _).mpr ⟨d.trans h,e⟩,fun _ l => prior _ _ _ l⟩
  have high (h : (a && b)=true) : ∀ t,¬alarm.fires (real n a b t) := by
    rw [Bool.and_eq_true] at h
    obtain ⟨rfl,rfl⟩ := h
    exact quiet _
  refine ⟨⟨?_,fun h => ⟨_,(low h).1⟩⟩,low,high⟩
  rintro ⟨t,g⟩
  cases h : a && b
  · rfl
  exact False.elim (high h _ g)

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
