import Rule30.CopperPadAlarm

/-! A cyclic tag program operating on 1 b followed by an even
number of zeros. Both words produce 10. The next head determines
whether a further zero is appended, changing the parity of the
generated tape and deciding between exhaustion and regeneration. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live plus)
open Pulse (Word)

def program : CTS.Program :=
  ⟨2,by decide,fun i => if i.val=0 then [true,false] else [false]⟩

def target : Plan.Target :=
  ⟨program,⟨1,by change 1<2;decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [true,false] else [false]).length≤2
    split <;> decide⟩

def zeros (m : Nat) := List.replicate (2*m) false
def input (n : Nat) (b : Bool) := true::b::zeros (52+n)
def tape (n : Nat) (b : Bool) := b::(zeros (52+n)++[true,false])
def batch (b : Bool) : Word := if b then [true,false,false] else [true,false]
def first (w : Word) := CTS.initial program w
def second (w : Word) : CTS.Config program := ⟨target.mark,w⟩
def current (n : Nat) (b : Bool) := state program (input n b)
def clear (s : CTS.Config program) := ¬CTS.halted s ∧ ¬target.marked s

private theorem zeroPair (m : Nat) : zeros (m+1)=false::false::zeros m := by
  rw [zeros,zeros,show 2*(m+1)=2*m+1+1 by omega,List.replicate_succ,List.replicate_succ]

private theorem one (b : Bool) (w : Word) : clear (first (b::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun e =>
    (by decide : (0:Nat)≠1) (congrArg Fin.val e.1)⟩

private theorem two (w : Word) : clear (second (false::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun e => Bool.false_ne_true (Option.some.inj e.2)⟩

private theorem sweep (m : Nat) (u : Word) :
    let y := first (zeros m++u)
    iterateSource CTS.next y (2*m)=first u ∧
    ∀ i<2*m,clear (iterateSource CTS.next y i) := by
  induction m with
  | zero => exact ⟨rfl,by omega⟩
  | succ m ih =>
    dsimp only
    rw [zeroPair,show 2*(m+1)=2+2*m by omega,plus]
    have y : iterateSource CTS.next (first (false::false::zeros m++u)) 2=first (zeros m++u) := by
      simp [iterateSource,first,CTS.initial,CTS.next,program]
    rw [y]
    refine ⟨ih.1,?_⟩
    intro i l
    match i with
    | 0 => exact one _ _
    | 1 => exact two _
    | i+2 =>
      rw [show i+2=2+i by omega,plus,y]
      exact ih.2 i (by omega)

variable (n : Nat) (b : Bool)

theorem generated : current n b 1=second (tape n b) := rfl

theorem nextBatch : current n b 2=first (zeros (52+n)++batch b) := by
  change CTS.next (current n b 1)=_
  rw [generated]
  cases b <;> simp [second,CTS.next,first,CTS.initial,target,program,tape,batch,List.append_assoc]

theorem atHead : target.marked (current n b 1) ↔ b=true :=
  ⟨fun h => Option.some.inj h.2,fun h => by rw [h];exact ⟨rfl,rfl⟩⟩

theorem activeSource : live program (input n b) 2 := by
  intro i l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> exact fun h => List.cons_ne_nil _ _ h

theorem afterPads :
    current n b (2+pads n)=first (batch b) ∧
    ∀ i<pads n,clear (current n b (2+i)) := by
  have f (i : Nat) : current n b (2+i)=
      iterateSource CTS.next (first (zeros (52+n)++batch b)) i := by
    rw [current,state,plus]
    change iterateSource CTS.next (current n b 2) i=_
    rw [nextBatch]
  refine ⟨(f _).trans (sweep (52+n) (batch b)).1,fun i l => ?_⟩
  rw [f]
  exact (sweep (52+n) (batch b)).2 i l

theorem drain : CTS.halted (current n true (2+pads n+6)) := by
  rw [current,state,plus]
  change CTS.halted (iterateSource CTS.next (current n true (2+pads n)) 6)
  rw [(afterPads n true).1]
  rfl

theorem cycle (i : Nat) :
    current n false (2+pads n+2*i)=first [true,false] := by
  induction i with
  | zero => exact (afterPads n false).1
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n false (2+pads n+2*i)) 2=_
    rw [ih]
    rfl

theorem continuing (i : Nat) : clear (current n false i) := by
  by_cases e : i<2
  · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact one _ _
    rw [generated]
    exact two _
  by_cases f : i<2+pads n
  · rw [show i=2+(i-2) by omega]
    exact (afterPads n false).2 _ (by omega)
  obtain ⟨k,h⟩ : ∃ k, i=2+pads n+2*k ∨ i=2+pads n+2*k+1 :=
    ⟨(i-(2+pads n))/2,by omega⟩
  rcases h with rfl|rfl
  · rw [cycle];exact one _ _
  rw [current,state,plus]
  change clear (CTS.next (current n false (2+pads n+2*k)))
  rw [cycle]
  exact two _

theorem outcome :
    (Halts CTS.next CTS.halted (first (input n b)) ↔ b=true) ∧
    (Halts CTS.next target.marked (first (input n b)) ↔ b=true) := by
  cases b
  · exact ⟨iff_of_false (fun ⟨i,h⟩ => (continuing n i).1 h) (by decide),
      iff_of_false (fun ⟨i,h⟩ => (continuing n i).2 h) (by decide)⟩
  exact ⟨iff_of_true ⟨_,drain n⟩ rfl,iff_of_true ⟨1,(atHead n true).mpr rfl⟩ rfl⟩

end Rule30.Copper.Pad
