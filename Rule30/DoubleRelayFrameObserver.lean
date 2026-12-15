import Rule30.DoubleRelayFrameSize

/-!
The observer reads four cells and advances by the same shift every
time. The judgment code stops the observation. Neither the width
nor an accumulator appears as an input to the rule.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At Tape site flow)
open Fixed (Bits)
open Blocks (Report clean labels)

def say (x : Row) (s : Int) := (read x s).token.emit (x s)

set_option maxRecDepth 2500 in
inductive Observed : Row → Int → Nat → List Report → Prop where
  | done {x s} (h : read x s=.judge) : Observed x s 1 (say x s)
  | step {x s n rs} (h : read x s≠.judge)
      (next : Observed (run x 143) (s-99) n rs) :
      Observed x s (n+1) (say x s++rs)

variable {x : Row} {s : Int} {n l : Nat} {rs vs : List Report}

theorem Observed.unique (h : Observed x s n rs) (g : Observed x s l vs) :
    n=l ∧ rs=vs := by
  induction h generalizing l vs with
  | done e =>
    cases g with
    | done _ => exact ⟨rfl,rfl⟩
    | step d _ => contradiction
  | step e _ ih =>
    cases g with
    | done _ => contradiction
    | step _ z =>
      obtain ⟨rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl⟩

theorem Observed.positive (h : Observed x s n rs) : 0<n := by
  cases h <;> omega

theorem Observed.judgment (h : Observed x s n rs) (i : Nat) (u : i<n) :
    read (run x (143*i)) (s-99*↑i)=.judge ↔ i+1=n := by
  induction h generalizing i with
  | done e =>
    have : i=0 := by omega
    subst i
    simpa [run] using e
  | @step x s n _ a z ih =>
    cases i with
    | zero => have := z.positive; simp [run,a,show n≠0 by omega]
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm,run_add,show s-99*↑(i+1:Nat)=s-99-99*↑i by omega,
        ih _ (by omega)]
      omega

theorem noStop (bs : Bits) : Role.judge ∉ levels bs := by
  have d (ts : Bits) (j : Nat) : Role.judge ∉ debit ts j ∧ Role.judge ∉ credit ts j := by
    induction ts generalizing j with
    | nil => simp [debit,credit]
    | cons b ts ih =>
      have a := ih (2*j)
      rw [credit]
      split <;> simp [debit,a]
  induction bs with
  | nil => simp [levels]
  | cons b bs ih =>
    have h := d bs 1
    simp [levels,ih,h]

theorem utter (r : Role) (p : List Role) (q : Bool) :
    labels (parts (r::p)) q=
      r.token.emit q++labels (parts p) (flow (clean r.token.role) q) := by
  rw [card]
  cases r.token with
  | idleY | idleX | hear _ => rfl
  | use k =>
    simp [Blocks.Token.role,Blocks.Token.emit,clean,labels,k.change]

variable {m : Nat} {q : Bool} {p : List Role}

theorem trace (e : Role.judge ∉ p) (h : At m x (deck (p++[Role.judge])) q) :
    Observed x (site m (deck (p++[Role.judge])).length) (p++[Role.judge]).length
      (labels (parts (p++[Role.judge])) q) := by
  induction p generalizing x q with
  | nil =>
    have a := localRead (r:=.judge) (p:=[]) h
    have b : say x (site m (deck [Role.judge]).length)=labels (parts [Role.judge]) q := by
      rw [say,a.1,a.2,utter]
      change _=_++[]
      rw [List.append_nil]
    rw [List.nil_append,←b]
    exact .done a.1
  | cons r p ih =>
    simp only [List.mem_cons,not_or] at e
    rw [List.cons_append] at h ⊢
    have a := localRead h
    have b := ih e.2 (next h)
    rw [←drift m r] at b
    rw [List.length_cons,utter,←show say x (site m (deck (r::(p++[Role.judge]))).length)=
      r.token.emit q by rw [say,a.1,a.2]]
    exact .step (by rw [a.1];exact Ne.symm e.1) b

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
