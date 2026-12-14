import Rule30.Branch
import Rule30.FiniteDriver

/-!
Turn a nonempty finite chain of scheduled tests into an endless
program on a fixed periodic background. The driver used to define the
seed is finite. No driver or reload operates during Rule 30 execution.
-/
namespace Rule30.BranchLoop
open Preload BranchRail Packet
open FiniteDriver (bit joint)
abbrev Driver := FiniteDriver.Machine

/-- One backward Rule 30 step is a four-state scan. -/
def inverse (g : Nat) : Driver where
  state := joint (bit (g.testBit 0)) (bit (g.testBit 1))
  out := fun s b => b ^^ (s.1 || s.2)
  next := fun s b => (b ^^ (s.1 || s.2),s.1)

theorem inverse_run (g : Nat) (v : Bits) : (inverse g).run v = pre g v := by
  have h (i : Nat) : (inverse g).history v i =
      (show (inverse g).state.Val from (restore g v (i+1), restore g v i)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [FiniteDriver.Machine.history,ih];rfl
  funext i
  rw [FiniteDriver.Machine.run,h]
  rfl

def rewindDriver (g : Nat) : Nat → Driver
  | 0 => FiniteDriver.Machine.identity
  | i+1 => (rewindDriver g i).comp (inverse (evolve g i))

theorem rewind_run (g t : Nat) (v : Bits) :
    (rewindDriver g t).run v = rewind g t v := by
  induction t generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [rewindDriver,FiniteDriver.Machine.combine,ih,inverse_run,rewind]

def waitDriver : Nat → Driver
  | 0 => FiniteDriver.Machine.identity
  | k+1 => (waitDriver k).comp (rewindDriver (Countdown.phase k) 12)

theorem wait_run (k : Nat) (v : Bits) : (waitDriver k).run v = plan k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [waitDriver,FiniteDriver.Machine.combine,ih,rewind_run,plan]

def load (s : Stage) : Driver :=
  FiniteDriver.Machine.delay (block s.ops (fun _ => false)) (room s.ops)

theorem load_run (s : Stage) (v : Bits) : (load s).run v = block s.ops v := by
  funext i
  rw [load,FiniteDriver.Machine.delay_ok]
  unfold block room
  split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega

def build : List Stage → Driver
  | [] => FiniteDriver.Machine.identity
  | s::ss => (load s).comp ((waitDriver (sample s.slot)).comp (build ss))

theorem delayed (s : Stage) (ss : List Stage) : (build (s::ss)).delayed := by
  unfold build load
  exact (FiniteDriver.Machine.delay_pos _ (by unfold room; omega)).comp _

theorem build_run (s : Stage) (ss : List Stage) (v : Bits) :
    (build (s::ss)).run v = block s.ops (plan (sample s.slot) ((build ss).run v)) := by
  rw [build,FiniteDriver.Machine.combine,load_run,FiniteDriver.Machine.combine,wait_run]

/-- At the start of a stage, all cells on the left are ready.
Nothing is assumed beyond the physical trit on the right. -/
structure Live (x : Row) (j : Int) (b : Bool) (v : Bits) : Prop where
  strip : ∀ n, Before x j n v
  state : Has x j 16 (trit.state (flag b))

variable {x : Row} {j : Int} {b : Bool} {v : Bits}

theorem once (u : List Stage) (h : Live x j b ((build u).run v)) :
    Live (run x (elapsed u)) (j+movement u) (answer u b) v := by
  induction u generalizing x j b with
  | nil => rw [movement,Int.add_zero]; exact h
  | cons s ss ih =>
    rw [build_run] at h
    have next (n : Nat) := advance (n:=n) s (h.strip (room s.ops+n)) h.state
    rw [elapsed,movement,run_add,← Int.add_assoc]
    exact ih (b:=s.result b) ⟨fun n => (next n).1,(next 0).2⟩

def wire (u : List Stage) := (build u).source

def seed (u : List Stage) (b : Bool) : Row := fun i =>
  if i < 0 then wire u (-1-i).toNat
  else if i < 16 then (trit.state (flag b)).testBit i.toNat else false

theorem tail (u : List Stage) :
    ∃ a p : Nat, 0 < p ∧ a+p ≤ (build u).state.count ∧ ∀ b,
      (∀ i < -(a:Int), seed u b (i-p) = seed u b i) ∧
      ∀ i ≥ 16, seed u b i = false := by
  obtain ⟨a,p,pos,bd,e⟩ := (build u).periodic
  refine ⟨a,p,pos,bd,fun b => ⟨?_,?_⟩⟩
  · intro i lt
    rw [seed,seed,if_pos (by omega),if_pos (by omega),
      show (-1-(i-↑p)).toNat = (-1-i).toNat + p by omega]
    exact e _ (by omega)
  · intro i hi
    rw [seed,if_neg (by omega),if_neg (by omega)]

theorem ready (u : List Stage) (b : Bool) : Live (seed u b) 0 b (wire u) := by
  constructor
  · intro n i _
    rw [seed,if_pos (by omega),show ((-1:Int)-(0-1-↑i)).toNat = i by omega]
  · intro i hi
    rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add]
    rfl

theorem append (u z : List Stage) (v : Bits) :
    (build (u++z)).run v = (build u).run ((build z).run v) := by
  induction u with
  | nil => rfl
  | cons s ss ih =>
    rw [List.cons_append,build_run,ih,build_run]

theorem restart (u : List Stage) (h : Live x j b (wire u)) :
    Live (run x (elapsed u)) (j+movement u) (answer u b) (wire u) := by
  have eq : (build u).run (wire u) = wire u := by
    cases u with
    | nil => rfl
    | cons s ss => exact (build _).fixed (delayed s ss)
  exact once u (v:=wire u) (by rwa [eq])

def evolution (u : List Stage) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => answer u (evolution u b n)

theorem forever (u : List Stage) (b : Bool) (n : Nat) :
    Live (run (seed u b) (n*elapsed u)) (↑n*movement u) (evolution u b n) (wire u) := by
  induction n with
  | zero => simpa [evolution,run] using ready u b
  | succ n ih =>
    rw [Nat.succ_mul,run_add,Int.natCast_succ,Int.add_mul,Int.one_mul,evolution]
    exact restart u ih

/-- Every intermediate sample on every iteration of a single row. -/
theorem checkpoint (u z : List Stage) (b : Bool) (n : Nat) :
    let t := n*elapsed (u++z)+elapsed u
    let j := ↑n*movement (u++z)+movement u
    run (seed (u++z) b) t (j+8) = answer u (evolution (u++z) b n) := by
  have eq : (build (u++z)).run (wire (u++z)) = wire (u++z) := by
    generalize u++z = v
    cases v with
    | nil => rfl
    | cons s ss => exact (build _).fixed (delayed s ss)
  rw [append] at eq
  have readyNext := forever (u++z) b n
  rw [← eq] at readyNext
  have hit := (once u readyNext).state 8 (by decide)
  rw [← run_add] at hit
  exact hit.symm.trans (by cases answer u (evolution (u++z) b n) <;> rfl)

theorem advances (s : Stage) (ss : List Stage) :
    0 < elapsed (s::ss) := by
  rw [elapsed,duration,Countdown.tick]
  omega

/-- An ordinary overwrite of the 16-cell trit leaves the same left
program. The theorem describes the resulting run without any further edits. -/
def write (x : Row) (j : Int) (b : Bool) : Row := fun i =>
  if j ≤ i ∧ i < j+16 then (trit.state (flag b)).testBit (i-j).toNat else x i

theorem overwrite (u : List Stage) (h : Live x j b (wire u)) (c : Bool) (n : Nat) :
    Live (run (write x j c) (n*elapsed u)) (j+↑n*movement u)
      (evolution u c n) (wire u) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,run,Int.natCast_zero,Int.zero_mul,Int.add_zero,evolution]
    constructor
    · intro m i hi
      rw [write,if_neg (by omega),h.strip m i hi]
    · intro i hi
      rw [write,if_pos (by omega),show (j+↑i-j).toNat = i by omega]
  | succ n ih =>
    rw [Nat.succ_mul,run_add,Int.natCast_succ,Int.add_mul,Int.one_mul,
      ← Int.add_assoc,evolution]
    exact restart u ih

end Rule30.BranchLoop
