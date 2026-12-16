import Rule30.TrackChimeHalt
import Rule30.DoubleRelayBobbinTrackLatchGaps

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

/-! A forward check on all concatenations of the eight appendants.
After a 13-command gap ending at an offset-2 high, the next gap
cannot be ten. A seven-command gap cannot end at offset three. -/

def flag (d n : Nat) := decide (d=12 ∧ n%4=1)
def good (d : Nat) (b : Bool) (n : Nat) : Prop :=
  5≤d ∧ d≤15 ∧ (d=6 → n%4≠0) ∧ (b=true → d≠9)
def tail (d : Nat) (b : Bool) := 5≤d ∧ d≤9 ∧ (b=true → d=5)

def clean : Nat → Bool → Word → Prop
  | d,b,[] => tail d b
  | d,b,false::w => clean (d+1) b w
  | d,b,true::w => good d b w.length ∧ clean 0 (flag d w.length) w

def complete (w : Word) :=
  w.length%4=0 ∧ ∀ d b, tail d b → clean d b w

theorem empty : complete [] := ⟨rfl,fun _ _ a=>a⟩

theorem append (a : clean d b u) (h : complete v) : clean d b (u++v) := by
  induction u generalizing d b with
  | nil => exact h.2 _ _ a
  | cons z u ih =>
    cases z
    · exact ih a
    have l := h.1
    have m : (u++v).length%4=u.length%4 := by rw [List.length_append];omega
    rw [List.cons_append,clean,good,flag,m]
    exact ⟨a.1,ih a.2⟩

theorem join (a : complete u) (h : complete v) : complete (u++v) :=
  ⟨by rw [List.length_append];have := a.1;have := h.1;omega,fun _ _ e=>append (a.2 _ _ e) h⟩

theorem letters (w : Word) : complete (Weave.input w) := by
  induction w with
  | nil => exact empty
  | cons x w ih =>
    rw [Weave.input,List.flatMap_cons]
    refine join ?_ ih
    refine ⟨by cases x <;> rfl,?_⟩
    intro d b h
    cases b <;> cases x <;> simp [Weave.letter,clean,tail,good,flag] at h ⊢ <;> omega

def payload (P : Word) := P.flatMap Shape.bit ++ Latch.suffix

theorem records (P : Word) (d : Nat) (b : Bool) (l : 4≤d) (r : d≤9)
    (f : b=true → d=5) : clean d b (payload P) := by
  induction P generalizing d b with
  | nil =>
    simp [payload,Latch.suffix,clean,good,tail,flag]
    all_goals omega
  | cons a P ih =>
    have z : (payload P).length%4=0 := by
      rw [payload,List.length_append,Shape.payload_length]
      change (8*P.length+12)%4=0
      omega
    change clean d b ((Shape.bit a++P.flatMap Shape.bit)++Latch.suffix)
    rw [List.append_assoc]
    change clean d b (Shape.bit a++payload P)
    cases a
    · change good (d+2) b ((payload P).length+5) ∧
        clean 5 (flag (d+2) ((payload P).length+5)) (payload P)
      exact ⟨by cases b <;> simp [good] at f ⊢ <;> omega,ih _ _ (by decide) (by decide) (fun _=>rfl)⟩
    change good (d+3) b ((payload P).length+4) ∧
      clean 4 (flag (d+3) ((payload P).length+4)) (payload P)
    refine ⟨by cases b <;> simp [good] at f ⊢ <;> omega,ih _ _ (by decide) (by decide) ?_⟩
    simp only [flag,decide_eq_true_eq];omega

theorem rule (P : Word) (i : Fin (table P).size) : complete ((table P).rules i) := by
  have h : (table P).rules i ∈ List.ofFn (table P).rules :=
    List.mem_ofFn.mpr ⟨_,rfl⟩
  rw [Latch.rules] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with a|a|a|a|a|a|a|a <;> rw [a]
  · refine ⟨rfl,fun d b l=>?_⟩;cases b <;> simp [clean,good,tail,flag] at l ⊢ <;> omega
  · refine ⟨rfl,fun d b l=>?_⟩;cases b <;> simp [clean,good,tail,flag] at l ⊢ <;> omega
  · exact letters [false]
  · exact letters [true]
  · exact ⟨rfl,fun d b h=>records [] d b (by have := h.1;omega) h.2.1 h.2.2⟩
  · refine ⟨?_,fun d b h=>records P d b (by have := h.1;omega) h.2.1 h.2.2⟩
    rw [List.length_append,Shape.payload_length]
    change (8*P.length+12)%4=0
    omega
  · exact empty
  · exact empty

end Rule30.TrackTriplet
