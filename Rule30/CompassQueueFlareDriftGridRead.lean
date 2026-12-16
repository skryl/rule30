import Rule30.CompassQueueFlareDriftGridLead

/-! A single-row reader recovers the whole source state on both branches. The phase bit beside the first missing high distinguishes short and long marks with no history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Scan (aphase zeros pairs turn turn_even turn_step pairs_end zeros_end spin Next high_one high_zero source)
open Duet (Cfg)
variable {w : Word} {k : Nat}

def locate (y : Row) : Nat → Option Nat
  | 0 => if y 2 then none else some 0
  | k+1 => match locate y k with
    | some q => some q
    | none => if y (2+shift (k+1)) then none else some (k+1)

def find (m : Nat) (y : Row) := if y 0 then locate y (7*m+6) else none
def long (m q : Nat) (z : Bool) := decide ((q+z.toNat)%2=m%2)

def display (m : Nat) (y : Row) : Cfg :=
  match find m y with
  | none => if y 0 then Scan.low (pairs (m+1)) else Scan.high (true::pairs m)
  | some q => if long m q (y (6+shift q)) then Scan.state m q else short m q

def delay (m : Nat) (y : Row) :=
  if (find m y).isSome then 858 else if y 0 then 857 else 859

theorem clear (h : ∀u≤k,x (2+shift u)=true) : locate x k=none := by
  induction k with
  | zero =>
    have q : x 2=true := h 0 (by decide)
    rw [locate,if_pos q]
  | succ k ih =>
    rw [locate,ih (fun _ l => h _ (by omega))]
    simp only [if_pos (h _ (Nat.le_refl _))]

theorem found (h : Site x q b) (e : q≤k) : locate x k=some q := by
  induction k with
  | zero =>
    have f := h.2.1
    rw [show q=0 by omega] at f ⊢
    rw [locate,if_neg (by rw [show x 2=false from f];decide)]
  | succ k ih =>
    rw [locate]
    by_cases u : q=k+1
    · subst q
      rw [clear (fun _ l => h.2.2.2 _ (by omega))]
      simp only [h.2.1,Bool.false_eq_true,if_false]
    rw [ih (by omega)]

theorem display_at (h : Site x q b) (e : q≤7*m+6) :
    display m x=(if long m q b then Scan.state m q else short m q) ∧ delay m x=858 := by
  have z : find m x=some q := by rw [find,if_pos h.1,found h e]
  simp only [display,delay,z,h.2.2.1]
  exact ⟨trivial,rfl⟩

theorem recover (h : j≤limit m i b) :
    long m (limit m i b-j) (odd j)=b := by
  unfold long odd
  cases b <;> simp [limit,span,Scan.span] at h ⊢ <;>
    by_cases e : j%2=1 <;> simp [e] <;> omega

theorem marked (l : i≤m) (e : j≤limit m i b) :
    let y := run (both.row (variant m i b)) (date j)
    display m y=Scan.source (variant m i b) j ∧ delay m y=858 := by
  have z := display_at (m:=m) ((release l b).sites e)
    (by unfold limit Scan.span span;split <;> omega)
  rw [recover e] at z
  refine ⟨z.1.trans ?_,z.2⟩
  cases b
  · exact (calculated l e).symm
  exact (Scan.written l e).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
