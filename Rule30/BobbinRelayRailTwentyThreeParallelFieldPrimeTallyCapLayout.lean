import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeTallyCapWord

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
No movement of the receiver or guard changes a variable assignment.
Only constant cells and literal copies occur anywhere on the whole row.
The nonperiodic part and deadline are bounded uniformly over thresholds.
-/

namespace Field.Pair.Prime.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington (Cycle rank)

variable {α : Type} {x y s : Tape} {n i k t r l m w j : Nat}

namespace Quota
open Rotor
open Rotor.Cap (drive detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

theorem warm (a : α → Bool) (u : Program α) (m j : Nat) (l : j<36+width (weight u)) :
    steps (seed a u m) 2 j=Weight.seed (script a (weight u)) j := by
  rw [Weight.warm]
  apply Machine.Fixed.tickSame (n:=36+width (weight u)) _ _ _ l
  intro k hk
  rw [seed,Weight.prepare,Rec.concat,Rec.concat]
  split
  · rfl
  exact Prime.early _ _ _ _ (by rw [Weight.span_layout,(fixed a (weight u)).1];omega)

theorem rest (a : α → Bool) (u : Program α) (m : Nat) :
    drop (steps (seed a u m) 2) (36+width (weight u))=fillTrace Switch.two (west u m) := by
  have h : Future (seed a u m) 36 Switch.two.reverse := by
    have e : history.reverse++pattern 2=Switch.two.reverse++((history.reverse++pattern 2).drop 2) := rfl
    have f := start a u m
    rw [e] at f
    exact (Live.split f).1
  have t : trace (steps (seed a u m) 2) 36 2=Switch.two := h
  rw [Rec.split,Repeat.before,t,seed,Rec.tail,Switch.shifted,
      ←(fixed a (weight u)).1,←Weight.span_layout,Switch.load_tail]

theorem pin (u : Program α) (m j : Nat) :
    ∃p : Positive.Pin α,∀a,steps (seed a u m) 2 j=Positive.load a p := by
  by_cases l : j<36+width (weight u)
  · obtain ⟨p,h⟩ := wires (weight u) [] [] (-↑j)
    refine ⟨p,fun a => ?_⟩
    have q := h a
    simp only [List.nil_append,List.append_nil,Weight.board,RingScan.row,
      if_neg (by omega : ¬0< -(j:Int)),Int.neg_neg,show (j:Int).toNat=j by omega] at q
    exact (warm a u m j l).trans q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have h (a : α → Bool) :
      steps (seed a u m) 2 (36+width (weight u)+k)=fillTrace Switch.two (west u m) k :=
    congrFun (rest a u m) k
  cases e : fillTrace Switch.two (west u m) k
  · exact ⟨.z,fun a => (h a).trans e⟩
  exact ⟨.o,fun a => (h a).trans e⟩

theorem projection (u : Program α) (m : Nat) :
    ∃p : Int → Positive.Pin α,∀a z,board a u m z=Positive.load a (p z) := by
  let p := fun j => Classical.choose (pin u m j)
  have h := fun j => Classical.choose_spec (pin u m j)
  exact ⟨Capped.stencil p (wall u m) (cap u m) (epochs u m),
    fun a z => Capped.projection p a _ _ _ z (fun j => h j a)⟩

def size (u : Program α) := 34+29*gates u+5*capacity u

private theorem tally (u : Program α) :
    gates (expand (reverseTerms u))=gates u ∧
    capacity (expand (reverseTerms u))=5*capacity u := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons t u ih =>
    change (4:Nat)^Rule30.Two.Barrington.rank t.1 + gates (expand (reverseTerms u)) =
        4^Rule30.Two.Barrington.rank t.1 + gates u ∧
      5*t.2+capacity (expand (reverseTerms u))=5*(t.2+capacity u)
    omega

theorem scaled (u : Program α) : work (expand (complement u))=size u := by
  have h := tally u
  change 29*(1+gates (expand (reverseTerms u)))+(5+capacity (expand (reverseTerms u)))=_
  unfold size
  omega

theorem budget (u : Program α) (m : Nat) :
    stop u m≤69000+25772*size u ∧ 10984+anchor u m≤38762+12940*size u := by
  obtain ⟨w,f,_⟩ := estimates (expand (complement u))
  rw [scaled] at w f
  change width (weight u)≤_ at w
  change fee (weight u)≤_ at f
  have h := charge u m
  have l : pad u m<40 := by unfold pad;omega
  have g : 5*limit u m≤size u := by unfold limit size;omega
  unfold base at h
  unfold stop Capped.stop anchor Terminal.origin wall
  omega

end Quota

end Field.Pair.Prime.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
