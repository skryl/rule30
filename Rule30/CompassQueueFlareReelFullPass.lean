import Rule30.CompassQueueFlareReelFull

/-! A second pass leaves one pair per high original phase-one operand. On an even input that pair is 01. On an odd input it is 00. Thus every exhaustion occurs in at most four commands per initial symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def odd (v : Word) := advance false v.length
def record (v : Word) := labels false v
def tally (v : Word) := (record v).count true
def fresh (v : Word) := written (record v)
def countAt (v : Word) := v.length+(fresh v).length
def survivors (v : Word) := written (List.replicate (tally v) (!odd v))
def bound (v : Word) := countAt v + (survivors v).length
def running (v : Word) := odd v=false ∧ true ∈ record v

variable {v : Word} {i j : Nat} {p : Bool}

theorem labels_iff (v : Word) (p : Bool) :
    true ∈ labels p v ↔ ∃i : Fin v.length,v[i.val]=true ∧ advance p i.val=true := by
  induction v generalizing p with
  | nil => simp [labels];intro i;exact Fin.elim0 i
  | cons b v ih =>
    have e : true ∈ labels p (b::v) ↔ (b=true ∧ p=true) ∨ true ∈ labels (!p) v := by
      cases b <;> simp [labels,eq_comm]
    rw [e,ih]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨i,l,h⟩)
      · exact ⟨⟨0,by simp⟩,rfl,rfl⟩
      refine ⟨⟨i.val+1,by simp⟩,l,?_⟩
      exact (toggle p i.val).trans h
    rintro ⟨⟨i,a⟩,h,l⟩
    cases i with
    | zero =>
      refine .inl ⟨h,?_⟩
      simpa [advance] using l
    | succ i =>
      refine .inr ⟨⟨i,by simpa using a⟩,h,?_⟩
      exact (toggle p i).symm.trans l

theorem first_pass (v : Word) : atStep v v.length=state (odd v) (fresh v) :=
  whole v false

theorem second_pass (v : Word) : atStep v (countAt v)=state (odd v) (survivors v) := by
  have a := first_pass v
  rw [atStep] at a
  rw [atStep,countAt,join,a,whole]
  have g : advance (odd v) (fresh v).length=odd v := by
    rw [advance,fresh,written_length,decide_eq_false (by omega),Bool.xor_false]
  rw [g,output,fresh,generated]
  rfl

theorem sparse (v : Word) : 2*tally v≤v.length := by
  match v with
  | [] => decide
  | [a] => cases a <;> decide
  | a::b::v =>
    have g := sparse v
    unfold tally record at *
    cases a <;> cases b <;> simp [labels,List.count_cons] <;> omega

theorem safe_bound (v : Word) : bound v≤4*v.length := by
  have a : (record v).length≤v.length := by
    rw [record,label_length];exact List.count_le_length
  have b := sparse v
  rw [bound,countAt,fresh,written_length,survivors,written_length,List.length_replicate]
  omega

theorem stops_early (e : ¬running v) : CTS.halted (atStep v (bound v)) := by
  have a := second_pass v
  rw [atStep] at a
  rw [atStep,bound,join,a,whole,output,survivors,generated]
  have y : (List.replicate (tally v) (!odd v)).count true=0 := by
    by_cases h : odd v=false
    · have t : tally v=0 := List.count_eq_zero.mpr (fun u => e ⟨h,u⟩)
      rw [t];rfl
    rw [show odd v=true by simpa using h]
    rw [List.count_eq_zero];simp
  rw [y,List.replicate_zero,show written []=[] by rfl]
  unfold state
  split <;> rfl

theorem spin (n : Nat) : CTS.next (CTS.next (low (live (n+1))))=low (live (n+1)) := by
  rw [live,(first_zero ..).2,(second_step ..).2,end_pair];rfl

theorem cycle (n j : Nat) : move (low (live (n+1))) (2*j)=low (live (n+1)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show 2*(j+1)=2*j+1+1 by omega,next,next,ih,spin]

theorem repeat_written (n : Nat) : written (List.replicate n true)=live n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change false::true::written (List.replicate n true)=_
    rw [ih];rfl

theorem survivors_eq (h : running v) : atStep v (countAt v)=low (live (tally v)) := by
  rw [second_pass,survivors,h.1,Bool.not_false,repeat_written]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
