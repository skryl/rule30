import Rule30.GridRevisitPhaseForkWakeSubtractRoundPlan

/-!
One orbit runs an arbitrary fixed body of commands indefinitely.
At every lap boundary a single raw cell carries the new control.
Replacing the cell on any lap preserves the infinite supply and
changes the subsequent execution exactly as a new control should.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
open LampStop.Borrow
open LampStop.Borrow.Triple
open LampStop.Borrow.Triple.Chain
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option maxHeartbeats 2400000

def mount (j : Int) (x : Row) (c : Bool) (p : List Job) : Row := fun i =>
  if i<j then Drum.western j (plan p).stream i
  else if i=j then false else if i=j+1 then c else x i
def Active (x : Row) (j : Int) (c : Bool) (p : List Job) :=
  ∀n,Port x j c (pack (plan p).stream n)
def clock (p : List Job) (n : Nat) := ticks p*n
def cursor (j : Int) (p : List Job) (n : Nat) := j+↑n*drift p-↑(clock p n)
def control (p : List Job) (c : Bool) : Nat → Bool
  | 0 => c
  | n+1 => Chain.eval (control p c n) p

variable {x : Row} {j : Int} {c : Bool} {p q : List Job}

theorem east (j : Int) (x : Row) (c : Bool) (p : List Job) (i : Int) (l : j+1<i) :
    mount j x c p i=x i := by
  rw [mount,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem change (j : Int) (x : Row) (c d : Bool) (p : List Job) :
    put (mount j x c p) (j+1) d=mount j x d p := by
  funext i
  by_cases h : i=j+1
  · subst i;simp [put,mount,show ¬j+1<j by omega,show j+1≠j by omega]
  simp [put,mount,h]

theorem mounted (j : Int) (x : Row) (c : Bool) (p : List Job) :
    Active (mount j x c p) j c p := by
  intro n
  constructor
  · intro t l
    have e (i : Int) (b : i+t<j) :
        run (mount j x c p) t i=run (Drum.western j (plan p).stream) t i := by
      apply light_cone
      intro a _ r
      rw [mount,if_pos (by omega)]
    rw [Nat.zero_add,pack_get,←Drum.west_read j (plan p).stream,readAt,readAt,
      e _ (by omega),e _ (by omega)]
  simp [readAt,mount,run,show ¬j+1<j by omega,show j+1≠j by omega]

theorem Active.raw (h : Active x j c p) : x (j+1)=c := (h 0).state

theorem Active.write (h : Active x j c p) (d : Bool) :
    Active (put x (j+1) d) j d p := fun n => (h n).write d

theorem Active.step (h : Active x j c p) (l : 0<width p) :
    Active (run x (ticks p)) (seam j p) (Chain.eval c p) p := by
  intro n
  have e := h (width p+n)
  rw [supply p l] at e
  exact Chain.step e

theorem Active.laps (h : Active x j c p) (l : 0<width p) (n : Nat) :
    Active (run x (clock p n)) (cursor j p n) (control p c n) p := by
  induction n with
  | zero => simpa [clock,cursor,control,run] using h
  | succ n ih =>
    have a : clock p (n+1)=clock p n+ticks p := Nat.mul_succ _ _
    have b : cursor j p (n+1)=seam (cursor j p n) p := by
      rw [cursor,cursor,a,seam,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
    rw [a,b,run_add,control]
    exact ih.step l

theorem Active.partial (h : Active x j c (p++q)) (l : 0<width (p++q)) (n k : Nat) :
    let r := p++q
    Port (run x (clock r n+ticks p)) (seam (cursor j r n) p) (Chain.eval (control r c n) p)
      (code q (pack (plan r).stream k)) := by
  have f := h.laps l n (width (p++q)+k)
  rw [supply _ l] at f
  dsimp only
  rw [run_add]
  exact reach f

theorem read (j : Int) (x : Row) (c : Bool) (p : List Job) (l : 0<width p) (n : Nat) :
    run (mount j x c p) (clock p n) (cursor j p n+1)=control p c n :=
  ((mounted j x c p).laps l n).raw

theorem diagnostic (j : Int) (x : Row) (c : Bool) (p : List Job) (l : 0<width p)
    (n : Nat) (d : Bool) :
    let y := run (mount j x c p) (clock p n)
    let i := cursor j p n
    y (i+1)=control p c n ∧
    ∀m,run (put y (i+1) d) (clock p m) (cursor i p m+1)=control p d m := by
  have a := (mounted j x c p).laps l n
  exact ⟨a.raw,fun m => ((a.write d).laps l m).raw⟩

theorem long (p : List Job) (l : 0<width p) (n : Nat) : n≤clock p n := by
  have h := timing p
  exact Nat.le_mul_of_pos_left _ (by omega : 0<ticks p)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
