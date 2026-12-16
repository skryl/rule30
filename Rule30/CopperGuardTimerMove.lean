import Rule30.CopperGuardTimerDelay

/-!
The online command. Read the head and the finite header at
the launch, then a second tap at pop. Neither the tape length
nor the tape contents are parameters. The timestamp and rank
are retained. There is no trial enumeration of candidate tapes.
-/
namespace Rule30.Copper.GuardTimer
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue.Fast (Clock shape fetchRaw)
open Queue.Binary (pop body capacity Loaded)
open GuardBeacon (due Move)

def wait (k n : Nat) (b bit : Bool) (emit : Word) :=
  pop k b+factor k n b*body emit+correction k n b bit

variable (c : Clock)

def head (f : Nat → Row) (k n : Nat) := f n (c.tap (k+1))

def nextBit (f : Nat → Row) (k n : Nat) (b : Bool) :=
  f (n+pop k b) (c.tap (k+2))

def output (s : List Nat) (f : Nat → Row) (k n : Nat) (b : Bool) :=
  if b then fetchRaw s (Queue.Binary.table c s.sum (f n)) (3*k) else []

def command (s : List Nat) (f : Nat → Row) (k n : Nat) : Option Nat :=
  let b := head c f k n
  if stop k n b then none else
    some (wait k n b (nextBit c f k n b) (output c s f k n b))

theorem popPositive (k : Nat) (b : Bool) : 0<pop k b := by
  rw [pop]
  exact Nat.mul_pos (Nat.two_pow_pos _) (by split <;> decide)

theorem online (s : List Nat) (f : Nat → Row) (k n d : Nat)
    (h : command c s f k n=some d) :
    n<n+pop k (head c f k n) ∧ n+pop k (head c f k n)≤n+d := by
  rw [command] at h
  split at h
  · contradiction
  obtain rfl := Option.some.inj h
  exact ⟨Nat.lt_add_of_pos_right (popPositive ..),by unfold wait;omega⟩

theorem liveCost (s : List Nat) (k : Nat) (b : Bool) (w : Word) :
    let n := due c k (b::w)
    wait k n b (nextBit c c.row k n b) (output c s c.row k n b)=
      Queue.Binary.wait c s (c.row n) k b w+GuardBeacon.lag c k := by
  dsimp only
  rw [wait,nextBit,corrected,scale,Queue.Binary.wait,output,
    show k+2+w.length=k+1+w.length+1 by omega,Nat.pow_succ _ (k+1+w.length)]

theorem valid {p : Program} (g : Loaded c p) {k : Nat} {v : Word}
    (l : v.length≤capacity c (Queue.Fast.raw p).length k) (d : Nat) :
    command c (shape p) c.row k (due c k v)=some d ↔ Move c (shape p) (c.row (due c k v)) d := by
  unfold command head
  rw [GuardBeacon.rawHead]
  dsimp only
  cases v with
  | nil =>
    rw [if_pos ((terminal c k []).mpr rfl)]
    exact iff_of_false (by simp) (GuardBeacon.still _ _ _ _)
  | cons b w =>
    rw [if_neg (mt (terminal c k (b::w)).mp (List.cons_ne_nil _ _)),List.headD_cons,
      liveCost,Queue.Binary.duration _ g,GuardBeacon.chosen c g l]
    simp [eq_comm]

theorem noMore (s : List Nat) (k : Nat) (v : Word) :
    command c s c.row k (due c k v)=none ↔ v=[] := by
  unfold command head
  rw [GuardBeacon.rawHead]
  dsimp only
  split
  · rename_i h
    exact iff_of_true rfl ((terminal c k v).mp h)
  rename_i h
  exact iff_of_false (by simp) (mt (terminal c k v).mpr h)

end Rule30.Copper.GuardTimer
