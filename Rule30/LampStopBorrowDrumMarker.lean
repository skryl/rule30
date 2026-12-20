import Rule30.LampStopBorrowDrumBoard
import Rule30.LampStopBorrowScript

/-!
A 28-site spatial word corresponds to 14 consecutive input pairs.
No legal finite program can contain this word on the input ray.
The proof carries three bounds for matches that cross instructions.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal (Digit)
open Script (Job)

def marker := 0x475362f

def target (t : Nat) : Digit := (decide (t%3≠1),decide (t%3≠1))

theorem target_eq (t : Nat) : stage 0 t=target t := by
  have h : ∀i : Fin 3,stage 0 i.val=target i.val := by decide +kernel
  have e : stage 0 t=stage 0 (t%3) := by
    simp only [stage];congr 1;omega
  rw [e,h ⟨t%3,by omega⟩]
  simp [target]

theorem mark : ∀ i : Fin 14, (Plate.word 14 marker)[i.val]'(by simp)
    =target i.val := by decide +kernel

/-- Upper bound at a complete instruction boundary, one per phase. -/
def cap (p : Fin 3) := if p.val=1 then 9 else 2

def score (b : Fin 3 → Nat) : Fin 3 → List Digit → Nat
  | p,[] => b p
  | p,d::v => if d=target p.val then score b (p+1) v+1 else 0

def span := score (fun _ => 0)

private def certified (w : List Digit) :=
  (∀p : Fin 3,score cap p w≤cap p) ∧
  (∀i : Fin 7,score cap 0 (w.drop i.val)≤13)

private theorem cert_zero : certified [(false,false)] := by unfold certified;decide +kernel

private theorem cert_sub : ∀q,certified (Single.program [q]) := by
  unfold certified;decide +kernel

set_option maxHeartbeats 20000000 in
private theorem cert_op : ∀k q,certified (Command.code k q) := by
  unfold certified;decide +kernel

structure Clean (w : List Digit) : Prop where
  short : ∀p,span p w≤cap p
  full : ∀i,span 0 (w.drop i)≤13

private theorem score_bound {v : List Digit} (h : Clean v) (p : Fin 3) (w : List Digit) :
    span p (w++v)≤score cap p w := by
  induction w generalizing p with
  | nil => exact h.short p
  | cons d w ih =>
    unfold span at *
    rw [List.cons_append,score,score]
    by_cases b : d=target p.val
    · rw [if_pos b,if_pos b];exact Nat.add_le_add_right (ih _) _
    rw [if_neg b,if_neg b];omega

private theorem attach {v w : List Digit} (h : Clean v)
    (c : certified w) (l : w.length≤7) : Clean (w++v) := by
  refine ⟨fun p => Nat.le_trans (score_bound h p w) (c.1 p),?_⟩
  intro i
  by_cases b : i<w.length
  · rw [List.drop_append_of_le_length (by omega)]
    exact Nat.le_trans (score_bound h 0 _) (c.2 ⟨i,by omega⟩)
  rw [show i=w.length+(i-w.length) by omega,List.drop_append]
  exact h.full (i-w.length)

theorem clean_zeros (n : Nat) : Clean (List.replicate n (false,false)) := by
  induction n with
  | zero =>
    refine ⟨fun p => Nat.zero_le _,?_⟩
    intro i
    simp [List.replicate,span,score]
  | succ n ih =>
    rw [List.replicate_succ]
    exact attach ih cert_zero (by decide)

private theorem clean_sub (w : List Bool) {v : List Digit} (h : Clean v) :
    Clean (Single.program w++v) := by
  induction w with
  | nil => exact h
  | cons q w ih => exact attach (w:=Single.program [q]) (v:=Single.program w++v) ih (cert_sub q) (by simp)

theorem clean (v : List Job) (n : Nat) :
    Clean (Script.code v++List.replicate n (false,false)) := by
  induction v with
  | nil => exact clean_zeros n
  | cons a v ih =>
    rw [Script.code_cons,List.append_assoc]
    cases a with
    | sub w => exact clean_sub w ih
    | op k q => exact attach (w:=Command.code k q) ih (cert_op k q) (by simp)

theorem forbidden {v : List Digit} (h : Clean v) (t : Nat)
    (w : List Digit) : v.drop t≠Plate.word 14 marker++w := by
  have f (a : List Digit) (p : Fin 3) :
      a.length≤span p a → ∀b,a.length≤span p (a++b) := by
    induction a generalizing p with
    | nil => intro _ _;exact Nat.zero_le _
    | cons d a ih =>
      intro e b
      unfold span at *
      rw [List.length_cons,score] at e
      rw [List.length_cons,List.cons_append,score]
      split <;> rename_i l
      · rw [if_pos l] at e;exact Nat.add_le_add_right (ih _ (by omega) b) _
      rw [if_neg l] at e;omega
  intro e
  have a := h.full t
  rw [e] at a
  have b := f (Plate.word 14 marker) 0 (by decide +kernel) w
  rw [Plate.word_length] at b
  omega

end Rule30.LampStop.Borrow.Drum
