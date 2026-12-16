import Rule30.DoubleRelayBobbinTrackLatchEdges

/-! The two literal generations of a sweep have exact end margins.
The long phase-five rule is handled as any number of ordinary records
followed by the same final record as phase four. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
open Weave (record letter)
set_option Elab.async false

def beginX (i : Nat) := i≤1
def endX (d : Nat) := d=7 ∨ d=8
def beginY (p : Bool) (i : Nat) := i=2 ∨ i=3 ∨ (p=true ∧ i=6)
def endY (p : Bool) (d : Nat) := if p then d=6 else d=9 ∨ d=10
def short (d : Nat) := d=5 ∨ d=6

theorem oneX (b : Bool) : Segment (letter b) beginX endX := by
  cases b
  · exact single (n:=0) rfl rfl (by decide) (by unfold beginX;decide) (Or.inr rfl)
  exact single (n:=1) rfl rfl (by decide) (by unfold beginX;decide) (Or.inl rfl)

theorem oneP (b : Bool) : Segment (record (some b)) (beginY true) short := by
  cases b
  · exact single (n:=2) rfl rfl (by decide) (Or.inl rfl) (Or.inr rfl)
  exact single (n:=3) rfl rfl (by decide) (Or.inr (Or.inl rfl)) (Or.inl rfl)

theorem wordX {w : Word} (e : w≠[]) : Segment (Weave.input w) beginX endX := by
  induction w with
  | nil => contradiction
  | cons a u ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input]
    by_cases z : u=[]
    · rw [z,show Weave.input []=[] by rfl,List.append_nil];exact oneX _
    apply (oneX a).join (ih z)
    intro i j l x y
    have g : (letter a).length=8 := by cases a <;> rfl
    unfold beginX at y
    unfold endX at x
    unfold inside
    omega

theorem zeroY (b : Bool) :
    Segment (Weave.middle [some b,none]) (beginY false) (endY false) := by
  cases b
  · exact single (n:=2) rfl rfl (by decide) (Or.inl rfl) (Or.inr rfl)
  exact single (n:=3) rfl rfl (by decide) (Or.inr (Or.inl rfl)) (Or.inl rfl)

theorem oneY (P : Word) :
    Segment (Weave.middle (P.map some++[none,some false])) (beginY true) (endY true) := by
  induction P with
  | nil => exact single (n:=6) rfl rfl (by decide) (Or.inr (Or.inr ⟨rfl,rfl⟩)) rfl
  | cons b u ih =>
    rw [List.map_cons,List.cons_append,Weave.middle,List.flatMap_cons,←Weave.middle]
    apply (oneP b).join ih
    intro i j l x y
    have g : (record (some b)).length=8 := by cases b <;> rfl
    unfold short at x
    unfold beginY at y
    unfold inside
    omega

theorem route (P : Word) (p b : Bool) :
    Segment (Weave.middle ((machine P).route p b)) (beginY p) (endY p) := by
  cases p
  · exact zeroY b
  cases b
  · exact oneY []
  change Segment (Weave.middle ((P.map some ++ [none]) ++ [some false] ++ [])) _ _
  rw [List.append_nil,List.append_assoc]
  exact oneY P

theorem wordY (P : Word) (p : Bool) {w : Word} (e : w≠[]) :
    Segment (Weave.middle (Weave.stream (machine P).compile (p,w))) (beginY p) (endY p) := by
  change Segment (Weave.middle (w.flatMap ((machine P).route p))) _ _
  induction w with
  | nil => contradiction
  | cons a u ih =>
    rw [List.flatMap_cons,Weave.middle,List.flatMap_append,←Weave.middle,←Weave.middle]
    by_cases z : u=[]
    · rw [z,List.flatMap_nil,show Weave.middle []=[] from rfl,List.append_nil];exact route _ _ _
    apply (route P p a).join (ih z)
    intro i j l x y
    have g := (route P p a).aligned
    unfold endY at x
    unfold beginY at y
    unfold inside
    cases p <;> simp only [if_true,if_false,Bool.false_eq_true,false_and,or_false] at * <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
