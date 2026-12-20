import Rule30.LampStopMeterTapReport

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000

/-!
A two-input switch with both register states available in the
unselected case. The two writers change disjoint fields. A selected
switch starts a true carry after four pulses, independent of eastern
data. Each unselected switch relays either bit in eight pulses.
-/

namespace Field.Machine.Finite.Beacon.Dispatch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def tile (a b : Bool) : Nat :=
  0xf8a3e2ea3e28f8a3e28f8a3e2ea3e28f8a3e28 ^^^
    (if a then 0x196d6000000000000 else 0) ^^^
    (if b then 0x65b416d05b416d600000000000000000 else 0)

def path (a b : Bool) :=
  parse (if a then "0000100010" else if b then "0001100000" else "0001000010")

theorem cells (a b : Bool) (i : Fin 152) :
    (tile a b).testBit i=(if 49≤i.val ∧ i.val<65 then (tile a false).testBit i
      else if 69≤i.val ∧ i.val<127 then (tile false b).testBit i
      else (tile false false).testBit i) := by
  revert a b i
  decide +kernel

theorem pins (a b : Bool) : (tile a b).testBit 64=a ∧ (tile a b).testBit 69=b := by
  cases a <;> cases b <;> decide

theorem extent (a b : Bool) : width (path a b)=152 := by cases a <;> cases b <;> rfl

open Link in
theorem relay (a b c : Bool) : Works (register c) (register c) (path a b) 8 := by
  by_cases h : a=true
  · subst a
    cases c
    · exact e16.follow (e37.follow (e4.follow (e26.follow (e89.follow (e11.follow
        (e37.follow (e4.follow (e94.follow e26))))))))
    · exact e26.follow (e16.follow (e37.follow (e4.follow (e94.follow (e26.follow
        (e16.follow (e37.follow (e81.follow e6))))))))
  have g : a=false := by cases a <;> simp_all
  subst a
  cases b <;> cases c
  · exact e16.follow (e37.follow (e4.follow (e94.follow (e26.follow (e16.follow
      (e37.follow (e4.follow (e94.follow e26))))))))
  · exact e26.follow (e16.follow (e37.follow (e81.follow (e6.follow (e26.follow
      (e16.follow (e37.follow (e81.follow e6))))))))
  · exact e16.follow (e37.follow (e4.follow (e94.follow (e94.follow (e26.follow
      (e16.follow (e37.follow (e4.follow e26))))))))
  exact e26.follow (e16.follow (e37.follow (e81.follow (e44.follow (e6.follow
    (e26.follow (e16.follow (e37.follow e4))))))))

variable {x : Tape} {n : Nat} {a b : Bool}

theorem activate (w : Window x (n+2) (150+2) (tile true true).testBit) :
    Running x (n+2+152) 4 true := by
  have s : Future x (n+2+(150+2)) ((stack 4).reverse++register true) := by
    apply free_ok (Range.inside w)
    decide +kernel
  obtain ⟨h,g⟩ := Live.split s
  exact ⟨h,⟨g⟩⟩

theorem spec (z : (a && b)=false) (j : Fin 152) :
    (tile a b).testBit j=prefixTape (path a b) empty j := by
  revert a b
  decide +revert +kernel

theorem packet (z : (a && b)=false) (w : Window x n 152 (tile a b).testBit) :
    drop x n=prefixTape (path a b) (drop x (n+152)) := by
  funext i
  by_cases l : i<152
  · exact (w i l).trans ((spec z ⟨i,l⟩).trans (early _ _ _ _ (by rw [extent];exact l)))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 152≤i)
  rw [←extent a b,late,drop,drop,Nat.add_assoc]

theorem gate (z : (a && b)=false) : Tap.Gate (path a b) 8 := by
  refine ⟨by decide,by rw [extent];decide,relay a b,?_⟩
  intro y s k c hn h d
  have w : Window y k 152 (tile a b).testBit := by
    intro j l
    change drop y k j=_
    rw [d,early _ _ empty _ (by rw [extent];exact l)]
    exact (spec z ⟨j,l⟩).symm
  have f := endStock d
  rw [extent] at f ⊢
  rw [←f]
  apply Tap.bridge (l:=150) (k:=8) (t:=90) hn h w (by decide) _ _ _ rfl rfl <;>
    cases a <;> cases b <;> cases c <;> first | contradiction | decide +kernel

end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
