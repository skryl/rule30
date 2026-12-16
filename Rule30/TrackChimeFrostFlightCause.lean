import Rule30.TrackChimeFrostFlightPair

/-! Counterfactual influence on each fastest west ray can only
be lost. The first broken pair is exactly the first such loss.
The interventions in this file are separate diagnostics. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def flip (x : Row) (i : Int) : Row := fun j => if j=i then !x j else x j

theorem remote (x : Row) (i j : Int) (k : Nat) (g : j<i-↑k) :
    run (flip x i) k j=run x k j := by
  induction k generalizing j with
  | zero => simp [run,flip,show j≠i by omega]
  | succ k ih =>
    simp only [run,Rule30.step,ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)]

def survives (x : Row) (n : Nat) (i : Int) (k : Nat) :=
  run (flip (run x n) i) k (i-↑k) ≠ run x (n+k) (i-↑k)

theorem alive (x : Row) (n : Nat) (i : Int) : survives x n i 0 := by
  simp [survives,run,flip]

theorem channel (x : Row) (n : Nat) (i : Int) (k : Nat) :
    survives x n i (k+1) ↔ survives x n i k ∧ run x (n+k) (i-↑k-1)=false := by
  rw [survives,survives,run_add _ n (k+1),run_add _ n k,
    show i-↑(k+1:Nat)=i-↑k-1 by omega,run,run,Rule30.step,Rule30.step,
    remote _ _ _ _ (by omega),remote _ _ _ _ (by omega),Int.sub_add_cancel,localRule,localRule]
  simp only [Ne,Bool.xor_right_inj]
  cases run (run x n) k (i-↑k-1) <;> simp

theorem irreversible (x : Row) (n : Nat) (i : Int) (k l : Nat) (e : k≤l) :
    survives x n i l → survives x n i k := by
  induction l with
  | zero => rw [show k=0 by omega];exact id
  | succ l ih =>
    by_cases a : k=l+1
    · rw [a];exact id
    exact fun z => ih (by omega) ((channel _ _ _ _).mp z).1

def both (x : Row) (n k : Nat) :=
  survives x n (↑n+15) k ∧ survives x n (↑n+14) k

theorem crossing (x : Row) (n k : Nat) :
    both x n (k+1) ↔ both x n k ∧ run x (n+k) (west n k-1)=false ∧
      run x (n+k) (west n k-2)=false := by
  simp only [both,channel,west,show (n:Int)+14-↑k-1=↑n+15-↑k-2 by omega]
  exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,⟨c,d⟩⟩⟩

theorem path (x : Row) (n k : Nat) (v : left x n 0=true) :
    both x n k ↔ travels x n k := by
  induction k with
  | zero => exact ⟨fun _ u h g => by omega,fun _ => ⟨alive _ _ _,alive _ _ _⟩⟩
  | succ k ih =>
    have c (a : travels x n k) : left x n k=true := by
      by_cases z : k=0
      · rw [z,v]
      exact ((Bool.and_eq_true _ _).mp (a _ (by omega) (Nat.le_refl _))).1
    rw [crossing,ih]
    constructor
    · rintro ⟨a,b,d⟩ j g l
      by_cases e : j=k+1
      · rw [e,pair,(transport _ _ _ (c a)).1,(transport _ _ _ (c a)).2,b,d]
        rfl
      exact a j g (by omega)
    intro h
    have a : travels x n k := fun u g l => h _ g (by omega)
    have b := h (k+1) (by omega) (Nat.le_refl _)
    rw [pair,(transport _ _ _ (c a)).1,(transport _ _ _ (c a)).2,Bool.and_eq_true,
      Bool.not_eq_true',Bool.not_eq_true'] at b
    exact ⟨a,b.2,b.1⟩

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem physical (n i : Nat) (g : Slate.start p w n=true) :
    both (row p w) n (7+i) ↔ on p w n (2*i)=true := by
  have a := (source p w n g 15 (by omega)).1
  rw [Ruler.frame,Bool.xor_false,(edge p w).1,Int.add_comm] at a
  have b : left (row p w) n 0=true := by simpa [left,west] using a
  exact (path _ n _ b).trans (flight _ _ _ _ g)

theorem failure (n r b k : Nat) (e : n=2^(origin p w+r)*b) (g : b%2=1)
    (l : 8+addr p w r/2≤k) : ¬both (row p w) n k := by
  rintro ⟨a,c⟩
  have f := (physical _ _ _ (addr p w r/2+1) (launched _ _ _ _ _ e)).mp
    ⟨irreversible _ _ _ _ _ (by omega) a,irreversible _ _ _ _ _ (by omega) c⟩
  have := (runTo _ _ _ _ _ e g _).mp f
  omega

end Rule30.TrackChime.Frost.Flight
