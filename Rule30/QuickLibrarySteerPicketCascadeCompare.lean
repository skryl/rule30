import Rule30.QuickLibrarySteerPicketCascadeTransfer

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cascade
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A diagnostic copy uses one change to site 9. Even an alarm
window straddling the intervention is checked. -/

def copy (x : Row) (n t : Nat) :=
  if t<4*n then run x t 0 else run (setPin (run x (4*n)) true) (t-4*n) 0

def report (x : Row) (n t : Nat) :=
  copy x n t=true ∧ copy x n (t+1)=false ∧ copy x n (t+2)=true

def compare (x : Row) (n d : Nat) :=
  if d=255 then ∀t,¬report x n t else
    report x n (4*n+4*d) ∧ ∀t<4*n+4*d,¬report x n t

variable {x : Row} {n d : Nat} {a b : Bool}

theorem unchanged (x : Row) (n t : Nat) (l : t<4*n+2) :
    copy x n t=run x t 0 := by
  unfold copy
  split
  · rfl
  rcases (show t=4*n ∨ t=4*n+1 by omega) with rfl|rfl
  · rw [Nat.sub_self];rfl
  rw [show 4*n+1-4*n=1 by omega,run_add]
  rfl

theorem later (x : Row) (n t : Nat) :
    report x n (4*n+t) ↔ alarm (setPin (run x (4*n)) true) t := by
  have a (j : Nat) : copy x n (4*n+j)=run (setPin (run x (4*n)) true) j 0 := by
    rw [copy,if_neg (by omega),Nat.add_sub_cancel_left]
  rw [report,a,Nat.add_assoc,a,Nat.add_assoc,a,alarm]

theorem crossing (h : Head x) (q : quiet x n)
    (g : answer (setPin (run x (4*n)) true) d) : compare x n d := by
  have a (t : Nat) (l : t<4*n) : ¬report x n t := by
    rw [report,unchanged _ _ _ (by omega),unchanged _ _ _ (by omega),unchanged _ _ _ (by omega)]
    exact h.beforeTrip q _ l
  unfold answer at g
  unfold compare
  split <;> rename_i e
  · rw [if_pos e] at g
    intro t
    by_cases l : t<4*n
    · exact a _ l
    rw [show t=4*n+(t-4*n) by omega,later]
    exact g _
  rw [if_neg e] at g
  refine ⟨(later _ _ _).mpr g.1,?_⟩
  intro t l
  by_cases k : t<4*n
  · exact a _ k
  rw [show t=4*n+(t-4*n) by omega,later]
  exact g.2 _ (by omega)

theorem Node.exchange (h : Node x a b 0) :
    compare x 9 (if receive a b then 255 else if a then 12 else 8) :=
  crossing h.head (fun k l => (h.waiting k (Or.inl l)).1) h.flip

theorem Node.indefinite (h : Node x a b 0) (g : receive a b=false)
    (m : Nat) (l : 9≤m) :
    (∀k,run x (4*k) 9=true) ∧
    compare x m (if m%2=(if a then 0 else 1) then 8 else 12) := by
  refine ⟨fun k => (h.waiting k (Or.inr g)).2,?_⟩
  have p := h.listens g m l
  have e : (phase (dest a b) (m-length a b)=13) ↔ (m%2=(if a then 0 else 1)) := by
    cases a <;> cases b <;> first | contradiction | (simp [phase,dest,length] <;> omega)
  simp only [e] at p
  exact crossing h.head (fun k _ => (h.waiting k (Or.inr g)).1) p

end Rule30.Quick.Seven.Library.Steer.Picket.Cascade
