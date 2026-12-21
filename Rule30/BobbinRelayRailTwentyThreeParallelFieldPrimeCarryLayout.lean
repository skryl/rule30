import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryLaunch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
A uniform stencil of constants and uncomplemented variable copies realizes
all assignments. The 240-cell western period and the empty east are fixed.
All score-dependent dynamics happen after initialization.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

open Rule30.Complexity
variable {α : Type}

namespace Input


theorem warm (a : α → Bool) (u : Tally.Program α) (j : Nat)
    (l : j<36+Tally.width (Tally.code u)) :
    steps (seed a u) 2 j=Weight.seed (Tally.script a (Tally.code u)) j := by
  rw [Weight.warm]
  apply Machine.Fixed.tickSame (n:=36+Tally.width (Tally.code u)) _ _ _ l
  intro k hk
  rw [seed,Weight.prepare,Rec.concat,Rec.concat]
  split
  · rfl
  exact Prime.early _ _ _ _ (by rw [Weight.span_layout,(Tally.fixed a (Tally.code u)).1];omega)

def rotated := fillTrace Switch.two stock

theorem stable (k : Nat) : rotated (240+k)=rotated k := by
  have e : rotated=Switch.load word rotated := by
    unfold rotated
    change fillTrace Switch.two stock=_
    exact (congrArg (fillTrace Switch.two) reload).trans (Switch.shifted word stock)
  have h := congrFun (Switch.load_tail word rotated) k
  rw [←e] at h
  exact h

theorem rest (a : α → Bool) (u : Tally.Program α) :
    drop (steps (seed a u) 2) (36+Tally.width (Tally.code u))=
      Switch.load (blocks (pad u)) rotated := by
  have h : Future (seed a u) 36 Switch.two.reverse := by
    have e : history.reverse++pattern 2=Switch.two.reverse++((history.reverse++pattern 2).drop 2) := rfl
    have f := start a u
    rw [e] at f
    exact (Live.split f).1
  have t : trace (steps (seed a u) 2) 36 2=Switch.two := h
  rw [Rec.split,Repeat.before,t,seed,Rec.tail,Switch.shifted,
      ←(Tally.fixed a (Tally.code u)).1,←Weight.span_layout,Switch.load_tail,
      west,Switch.shifted]
  rfl

theorem outside (a : α → Bool) (u : Tally.Program α) :
    (∀z,0<z → board a u z=false) ∧
    ∀k : Nat, board a u (-↑(wall u+k:Nat))=rotated k := by
  refine ⟨fun z hz => by simp [board,RingScan.row,hz],?_⟩
  intro k
  have e : drop (steps (seed a u) 2) (wall u)=rotated := by
    rw [wall,Rec.split,rest,←span_blocks,Switch.load_tail]
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (↑(wall u+k:Nat):Int).toNat=wall u+k by omega]
  exact congrFun e k

theorem pin (u : Tally.Program α) (j : Nat) :
    ∃p : Positive.Pin α,∀a,steps (seed a u) 2 j=Positive.load a p := by
  by_cases l : j<36+Tally.width (Tally.code u)
  · obtain ⟨p,h⟩ := Tally.wires (Tally.code u) [] [] (-↑j)
    refine ⟨p,fun a => ?_⟩
    have q := h a
    simp only [List.nil_append,List.append_nil,Weight.board,RingScan.row,
      if_neg (by omega : ¬0< -(j:Int)),Int.neg_neg,show (j:Int).toNat=j by omega] at q
    exact (warm a u j l).trans q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  let s := Switch.load (blocks (pad u)) rotated
  have h (a : α → Bool) :
      steps (seed a u) 2 (36+Tally.width (Tally.code u)+k)=s k := congrFun (rest a u) k
  cases e : s k
  · exact ⟨.z,fun a => (h a).trans e⟩
  exact ⟨.o,fun a => (h a).trans e⟩

theorem projection (u : Tally.Program α) :
    ∃p : Int → Positive.Pin α,∀a z,board a u z=Positive.load a (p z) := by
  let p := fun j => Classical.choose (pin u j)
  have h := fun j => Classical.choose_spec (pin u j)
  refine ⟨fun z => if 0<z then .z else p (-z).toNat,?_⟩
  intro a z
  by_cases e : 0<z
  · simp [board,RingScan.row,e,Positive.load]
  simp only [board,RingScan.row,if_neg e]
  exact h _ a

theorem budget (a : α → Bool) (u : Tally.Program α) :
    wall u≤1312+12940*Tally.work u ∧
    amount a u≤78+763*Tally.work u := by
  have p := Tally.length u
  have q := Tally.area (Tally.code u)
  have r := Tally.bounded a u
  have s : Tally.capacity u≤Tally.work u := by unfold Tally.work;omega
  unfold wall amount base pad
  omega


def detector (u : Tally.Program α) := Slots.detector (wall u+2)
def date (a : α → Bool) (u : Tally.Program α) := Slots.date (amount a u)-2

theorem first (a : α → Bool) (u : Tally.Program α) :
    (detector u).fires (Rule30.run (board a u) (date a u)) ∧
    ∀t<date a u,¬(detector u).fires (Rule30.run (board a u) t) := by
  have e := Slots.bound (amount a u)
  have h (t : Nat) (l : t≤date a u) :
      (detector u).fires (Rule30.run (board a u) t) ↔ t=date a u := by
    unfold date at l ⊢
    rw [detector,board,Slots.detected,Slots.Event,←steps_add,
        show wall u+2+41+t=wall u+41+(2+t) by omega,←Slots.Event,
        Slots.thenWord (guard u) (raw a u) (by omega)]
    omega
  refine ⟨(h _ (Nat.le_refl _)).mpr rfl,?_⟩
  intro t l
  rw [h t (by omega)]
  omega

theorem faithful (a b : α → Bool) (u : Tally.Program α) :
    date a u=date b u ↔ Tally.total a u=Tally.total b u := by
  have h := Slots.bound (amount a u)
  have e := Slots.bound (amount b u)
  unfold date
  constructor
  · intro l
    have f := Slots.injective (show Slots.date (amount a u)=Slots.date (amount b u) by omega)
    unfold amount at f
    omega
  intro l
  unfold amount
  rw [l]

end Input

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
