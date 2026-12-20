import Rule30.BobbinRelayShadowJoin

/-!
A single actual gate value determines the whole raw outgoing word at
every sufficiently large return. A second theorem checks a copy whose
one changed cell is at site zero on tick four.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Control
open RingScan Carry
set_option Elab.async false

def clock (d : Nat) := 2^d-1

def trial (x : Tape) (v : Bool) : Row :=
  fun p => if p=0 then v else run (row x) 4 p

theorem moved (x : Tape) (v : Bool) (j : Int) :
    row (edit x v) j=trial x v (j+4) := by
  have h := saved x 4 j
  rw [run_eq] at h
  change row (steps x 4) j=run (row x) 4 (j+4) at h
  rw [trial,← h]
  by_cases zero : j+4=0
  · have e : j = -4 := by omega
    subst j
    rfl
  rw [if_neg zero,row,row]
  split
  · rfl
  exact if_neg (by omega : (-j).toNat ≠ 4)

theorem translate (x : Tape) (v : Bool) (t : Nat) (j : Int) :
    run (row (edit x v)) t j=run (trial x v) t (j+4) := by
  induction t generalizing j with
  | zero => exact moved x v j
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,
      show j-1+4=j+4-1 by omega,show j+1+4=j+4+1 by omega]

theorem precise (a b : Bool) (s : Tape) (v : Bool) (j : Int) :
    trial (body a b s) v j ≠ run (row (body a b s)) 4 j ↔
      j=0 ∧ v≠(a && b) := by
  by_cases h : j=0
  · subst j;simp [trial,generated]
  · simp [trial,h]

theorem directs (a b : Bool) (s : Tape) (v : Bool) (d i : Nat) (inside : 30+i<d) :
    run (trial (body a b s) v) (clock d-4) (↑(clock d)-↑(30+i:Nat)) =
      send (key v) s i := by
  have p : d < 2^d := Nat.lt_two_pow_self
  have h := observe (edit (body a b s) v) d 5 (30+i) (by omega) inside
  have e := congrFun (launch a b s v) i
  rw [drop] at e
  rw [atTime,Cascade.frame,Int.zero_add,translate,e] at h
  rw [show date d 5=clock d-4 by unfold clock date;omega,
      show ↑(clock d-4:Nat)-↑(30+i:Nat)+(4:Int)=↑(clock d)-↑(30+i:Nat)
        by unfold clock;omega] at h
  exact h

theorem executes (a b : Bool) (s : Tape) (d i : Nat) (inside : 30+i<d) :
    run (row (body a b s)) (clock d) (↑(clock d)-↑(30+i:Nat)) =
      send (key (a && b)) s i := by
  have e : trial (body a b s) (a && b) = run (row (body a b s)) 4 := by
    funext j
    exact Classical.byContradiction (fun ne => ((precise a b s _ j).mp ne).2 rfl)
  have h := directs a b s (a && b) d i inside
  have p : d < 2^d := Nat.lt_two_pow_self
  have r : 4≤clock d := by unfold clock;omega
  rw [e,←run_add,Nat.add_sub_of_le r] at h
  exact h

theorem blankProgram (q : Bool) (i : Nat) : send (key q) dark i=q := by
  have h (n : Nat) : carry (key q) dark n=key q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [carry,ih];cases q <;> rfl
  rw [send,h]
  cases q <;> rfl

theorem copies (a b v : Bool) (d i : Nat) (inside : 30+i<d) :
    run (row (body a b dark)) (clock d) (↑(clock d)-↑(30+i:Nat))=(a && b) ∧
    run (trial (body a b dark) v) (clock d-4) (↑(clock d)-↑(30+i:Nat))=v := by
  rw [executes _ _ _ _ _ inside,directs _ _ _ _ _ _ inside,blankProgram,blankProgram]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Control
