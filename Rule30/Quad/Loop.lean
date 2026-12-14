import Rule30.Quad.Test
import Rule30.BranchLoop

/-!
Compile a finite list of four-state tests into a periodic input field.
The finite driver describes only the initial row. Every arrival and
every recorded output then belongs to the same Rule 30 orbit.
-/
namespace Rule30.Quad.Loop
open Packet
open Preload (Bits Before)
open FiniteDriver (Machine)
open BranchLoop (rewindDriver waitDriver rewind_run wait_run)

def far : Nat → Machine
  | 0 => Machine.identity
  | i+1 => (rewindDriver 0x10fc710 12).comp (far i)

theorem far_run (k : Nat) (v : Bits) : (far k).run v = undo k v := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [far,Machine.combine,ih,rewind_run]
    rfl

def near (w : Q) : Nat → Machine
  | 0 => Machine.identity
  | i+1 => (near w i).comp (rewindDriver (evolve (receiver w) (12*i)) 12)

theorem near_run (w : Q) (k : Nat) (v : Bits) : (near w k).run v = rewindStrip w k v := by
  induction k generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [near,Machine.combine,ih,rewind_run,rewindStrip]

def handle (w : Q) :=
  (Machine.delay (fun i => (receiver w).testBit (325-i)) 326).comp
    ((near w 13).comp (far 6))

theorem handle_run (w : Q) (v : Bits) : (handle w).run v = emit w v := by
  funext i
  rw [handle,Machine.combine,Machine.combine,near_run,far_run,Machine.delay_ok,emit]

def feed (s : Stage) := Machine.delay (block s.ops (fun _ => false)) (box s.ops)

theorem feed_run (s : Stage) (v : Bits) : (feed s).run v = block s.ops v := by
  funext i
  rw [feed,Machine.delay_ok]
  unfold block box
  split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega

def build : List Stage → Machine
  | [] => Machine.identity
  | s::ss =>
    (feed s).comp ((waitDriver (launch s.turns)).comp ((handle s.key).comp (build ss)))

theorem delayed (s : Stage) (ss : List Stage) : (build (s::ss)).delayed := by
  rw [build,feed]
  exact (Machine.delay_pos _ (by unfold box;omega)).comp _

theorem build_run (s : Stage) (ss : List Stage) (v : Bits) :
    (build (s::ss)).run v = s.load ((build ss).run v) := by
  rw [build,Machine.combine,feed_run,Machine.combine,wait_run,Machine.combine,handle_run,Stage.load]

def wire (u : List Stage) := (build u).source

theorem fixed (u : List Stage) : (build u).run (wire u) = wire u := by
  cases u with
  | nil => rfl
  | cons s ss => exact (build _).fixed (delayed s ss)

theorem concat (u z : List Stage) (v : Bits) :
    (build (u++z)).run v = (build u).run ((build z).run v) := by
  induction u with
  | nil => rfl
  | cons s ss ih =>
    rw [List.cons_append,build_run,ih,build_run]

def total : List Stage → Nat
  | [] => 0
  | s::ss => s.duration + total ss

def drift : List Stage → Int
  | [] => 0
  | s::ss => s.shift + drift ss

def answer (u : List Stage) (q : Q) := u.foldl (fun a s => s.result a) q

def loop (u : List Stage) (q : Q) : Nat → Q
  | 0 => q
  | n+1 => answer u (loop u q n)

structure Live (x : Row) (j : Int) (q : Q) (v : Bits) : Prop where
  strip : ∀ n, Before x j n v
  state : Register x j q

variable {x : Row} {j : Int} {q : Q} {v : Bits} {s : Stage}

theorem Live.next (h : Live x j q (s.load v)) :
    Live (run x s.duration) (j+s.shift) (s.result q) v :=
  ⟨fun n => (s.advance (h.strip (s.room+n)) h.state).1,
    (s.advance (h.strip (s.room+0)) h.state).2⟩

theorem Live.change (h : Live x j q (s.load v)) (t : Q) :
    Live (run (edit (run x s.delay) (j+s.atPort) s.key t) 72)
      (j+s.shift) (mix t (s.value q)) v :=
  ⟨fun n => (s.alter (h.strip (s.room+n)) h.state t).1,
    (s.alter (h.strip (s.room+0)) h.state t).2⟩

theorem Live.port (h : Live x j q (s.load v)) (m : Nat) :
    Port (run x s.delay) (j+s.atPort) m v s.key (s.value q) :=
  s.meet (h.strip (s.room+m)) h.state

theorem pass (u : List Stage) (h : Live x j q ((build u).run v)) :
    Live (run x (total u)) (j+drift u) (answer u q) v := by
  induction u generalizing x j q with
  | nil => rw [drift,Int.add_zero];exact h
  | cons s ss ih =>
    rw [build_run] at h
    rw [total,drift,run_add,←Int.add_assoc]
    exact ih h.next

theorem restart (u : List Stage) (h : Live x j q (wire u)) :
    Live (run x (total u)) (j+drift u) (answer u q) (wire u) :=
  pass u (v:=wire u) (by rwa [fixed])

theorem iterate (u : List Stage) (h : Live x j q (wire u)) (n : Nat) :
    Live (run x (n*total u)) (j+↑n*drift u) (loop u q n) (wire u) := by
  induction n with
  | zero => simpa [loop,run]
  | succ n ih =>
    rw [Nat.succ_mul,run_add,Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc,loop]
    exact restart u ih

def seed (u : List Stage) (q : Q) : Row := fun i =>
  if i < 0 then wire u (-1-i).toNat
  else if i < 22 then (state q).testBit i.toNat else false

theorem tail (u : List Stage) :
    ∃ a p : Nat, 0 < p ∧ a+p ≤ (build u).state.count ∧ ∀ q,
      (∀ i < -(a:Int), seed u q (i-p) = seed u q i) ∧
      ∀ i ≥ 22, seed u q i = false := by
  obtain ⟨a,p,pos,bd,e⟩ := (build u).periodic
  refine ⟨a,p,pos,bd,fun q => ⟨?_,?_⟩⟩
  · intro i lt
    rw [seed,seed,if_pos (by omega),if_pos (by omega),
      show (-1-(i-↑p)).toNat = (-1-i).toNat + p by omega]
    exact e _ (by omega)
  · intro i hi
    rw [seed,if_neg (by omega),if_neg (by omega)]

theorem ready (u : List Stage) (q : Q) : Live (seed u q) 0 q (wire u) := by
  constructor
  · intro n i hi
    rw [seed,if_pos (by omega),show ((-1:Int)-(0-1-↑i)).toNat = i by omega]
  · intro i hi
    rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add]
    rfl

theorem forever (u : List Stage) (q : Q) (n : Nat) :
    Live (run (seed u q) (n*total u)) (↑n*drift u) (loop u q n) (wire u) := by
  have z := iterate u (ready u q) n
  rwa [Int.zero_add] at z

theorem visit (u z : List Stage) (q : Q) (n : Nat) :
    let t := n*total (u++z)+total u
    let j := ↑n*drift (u++z)+drift u
    Live (run (seed (u++z) q) t) j (answer u (loop (u++z) q n))
      ((build z).run (wire (u++z))) := by
  have eq := fixed (u++z)
  rw [concat] at eq
  have h := forever (u++z) q n
  rw [←eq] at h
  dsimp only
  rw [run_add]
  exact pass u h

end Rule30.Quad.Loop
