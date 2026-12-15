import Rule30.TwoSixValveParallelClock

/-!
Rerun scanner searches, setup waits and all target comparisons
with only nearest-neighbor divider clocks.
-/
namespace Rule30.Two.Six.Valve.Learn.Parallel
open Arithmetic (Tape)
open Ray.Field (Board)
open Track (First)
open Track.Fleet (Job)

/-- Consecutive scanner pulses on the actual discovered site. -/
def adjacent (s : Board) (u : Cursor) (a b : Nat) :=
  let clk := clocked (Pipe.live s u.prev) u.width u.now
  clk a=true ∧ a<b ∧ clk b=true ∧ ∀ c, a<c → c<b → clk c=false

inductive Searching (s : Board) (u : Cursor) : Int → Nat → Nat → Int → Prop where
  | found {j : Int} {a b : Nat} :
      adjacent s u a b → trial s u j b≠trial s u j a → Searching s u j a b j
  | move {j k : Int} {a b c : Nat} :
      adjacent s u a b → trial s u j b=trial s u j a →
      Searching s u (j-1) b c k → Searching s u j a c k

inductive Scanned (s : Board) : Nat → Cursor → Prop where
  | start : Scanned s 0 ⟨0,fun _ => 14,0⟩
  | more {n t : Nat} {j : Int} {u : Cursor} :
      Scanned s n u → Searching s u (u.prev-1) 0 t j → Scanned s (n+1) (add u t j)

def aux (x : Tape) (w a t : Nat) :=
  if w=0 then true else decide (a<t) && clocked x (w-1) a (t-a)

def setup (x : Tape) (z : Cursor) (w a lag t : Nat) :=
  ∃ b, First (aux x w a) a b ∧
    let d := max (a+lag+3) (max z.now b)+((14-z.prev).toNat+2)
    First (aux x w d) d t

def matchesNow (s : Board) (p : Crew) (w a n : Nat) (goal : Tape) (t : Nat) :=
  clocked (sample s p (w-1)) w a (t-a) &&
    decide (∀ j : Fin n, sample s p (w+j.val) t=goal j.val)

def request (s : Board) (p : Crew) (z : Cursor) (w a lag n : Nat) (goal : Tape) (t : Nat) :=
  ∃ b, setup (sample s p (w-2)) z w a lag b ∧ First (matchesNow s p w a n goal) b t

inductive Jobs (s : Board) (p : Crew) : Nat → Nat → List Job → Prop where
  | start (t : Nat) : Jobs s p 0 t []
  | more {w a b t c e n i lag : Nat} {xs : List Job} {z : Cursor} {goal : Tape} {d : Nat} :
      Jobs s p w a xs → Scanned s (w+n) z →
      request s p z w a lag n goal t → (0<n ∧ n≤6 ∧ i≤n) → a≤b → b≤t → t≤d →
      Jobs s p (w+i) t (⟨w+n,c,e,b,d⟩::xs)

variable {s : Board} {u : Cursor} {j k : Int} {a b n w : Nat} {p : Crew} {xs : List Job}

theorem adj : adjacent=Adjacent := by
  unfold adjacent Adjacent pulse
  rw [equivalent]

theorem search : Searching s u j a b k ↔ Pursue s u j a b k := by
  constructor
  · intro h
    induction h with
    | found f e => exact .found (adj ▸ f) e
    | move f e _ ih => exact .move (adj ▸ f) e ih
  intro h
  induction h with
  | found f e => exact .found (adj.symm ▸ f) e
  | move f e _ ih => exact .move (adj.symm ▸ f) e ih

theorem scan : Scanned s n u ↔ Scan s n u := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | more _ e ih => exact .more ih (search.mp e)
  intro h
  induction h with
  | start => exact .start
  | more _ e ih => exact .more ih (search.mpr e)

theorem requested : request=Request := by
  unfold request Request setup Schedule aux waitFor matchesNow accepts
  rw [equivalent]

theorem replay : Jobs s p w a xs ↔ Replay s p w a xs := by
  constructor
  · intro h
    induction h with
    | start => exact .start _
    | more _ e r l a b c ih =>
      rw [requested] at r
      exact .more ih (scan.mp e) r l a b c
  intro h
  induction h with
  | start => exact .start _
  | more _ e r l a b c ih =>
    rw [←requested] at r
    exact .more ih (scan.mpr e) r l a b c

end Rule30.Two.Six.Valve.Learn.Parallel
