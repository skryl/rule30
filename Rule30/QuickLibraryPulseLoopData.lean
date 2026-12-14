import Rule30.QuickLibraryPulseLoopAlarm
import Rule30.QuickLibraryPulseMemory

/-!
The two control settings use the same memory from site ten on.
There are probe arguments selecting a literal old bit at site 14
or 16 by a third independent bit at site 13.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop
open Packet (evolve)
open Plan.Packed
open Rotor.Front.Pair.Compass.Port.Wake.Archive (shift_run restore restore_eq top_run)
open Watched (Top)

variable {b : Bool} {w n i : Nat}

def load (b : Bool) (y : Nat) := join 1 10 (tag b) y

theorem load_low (b : Bool) (y : Nat) (hi : i<10) :
    (load b y).testBit i=(tag b).testBit i := by
  simpa [load,bit] using
    (join_left (L:=1) (n:=10) (x:=tag b) (y:=y) (j:=0) (by decide) hi)

theorem load_high (b : Bool) (y i : Nat) :
    (load b y).testBit (10+i)=y.testBit i := by
  simpa [load,bit,show 10+i-10=i by omega] using
    (join_right (L:=1) (x:=tag b) (y:=y) (n:=10) (i:=10+i) (j:=0) (by omega))

private theorem low_reg (h : ∀ j<10,w.testBit j=(tag b).testBit j) : Reg b w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases a : j<len b
  · rw [decide_eq_true a,Bool.true_and,h _ (by cases b <;> simp [len] at a <;> omega)]
  rw [decide_eq_false a,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show tag b<2^(len b) by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt a)))).symm

theorem loaded (b : Bool) (y : Nat) : Reg b (load b y) :=
  low_reg fun _ hi => load_low b y hi

theorem Reg.unpack (h : Reg false w) : load false (w >>> 10)=w := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases a : j<10
  · rw [load_low _ _ a,←show w%2^10=tag false from h,Nat.testBit_mod_two_pow,
      decide_eq_true a,Bool.true_and]
  obtain ⟨i,rfl⟩ : ∃ i, j=10+i := ⟨j-10,by omega⟩
  rw [load_high,Nat.testBit_shiftRight]

def response (y : Nat) := sense (load false y)

theorem Reg.probed (h : Reg b w) :
    (Cmd.probe.next w).testBit 2=(!b && response (w >>> 10)) := by
  rw [(h.next .probe).bit,Cmd.out,response]
  cases b with
  | false => rw [h.unpack]
  | true => simp only [Bool.not_true,Bool.false_and]

private theorem same (a t : Nat) : evolve a t=Rotor.Front.evolve a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [evolve,ih,Rotor.Front.evolve];rfl

/-- Either reset produces exactly the same result from site nine on. -/
theorem set_rest (w : Nat) :
    (Cmd.set false).next w >>> 9=(Cmd.set true).next w >>> 9 := by
  have code : (Cmd.set false).code >>> 9=(Cmd.set true).code >>> 9 := by decide
  rw [Cmd.next,Cmd.next,same,same,shift_run,shift_run]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun x : Nat => x.testBit i) code
  simp only [Nat.testBit_shiftRight] at h
  simp only [Cmd.input,join,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_and,h]

theorem Cmd.saved (c : Cmd) (w : Nat) : restore 52 (c.next w)=c.input w := by
  rw [Cmd.next,same,restore_eq]

theorem Cmd.unpack (c : Cmd) (w : Nat) : c.input w >>> 52=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight]
  simpa [Cmd.input,bit,show 52+i-52=i by omega] using
    (join_right (L:=1) (x:=c.code) (y:=w) (n:=52) (j:=0) (i:=52+i) (by omega))

def rewind : Nat → Nat → Nat
  | 0,y => y
  | k+1,y => rewind k (restore 52 y >>> 52)

theorem recover (s : Script) (w k m : Nat) :
    rewind m (word s w (k+m))=word s w k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rewind,←Nat.add_assoc,word,Cmd.saved,Cmd.unpack,ih]

private theorem code_bit (c : Cmd) (w i : Nat) (hi : i<52) :
    (c.input w).testBit i=c.code.testBit i := by
  simpa only [Cmd.input,bit,Nat.one_mul,Nat.add_zero] using
    (join_left (L:=1) (n:=52) (x:=c.code) (y:=w) (j:=0) (by decide) hi)

theorem recorded (s : Script) (w k i : Nat) (hi : i<52) :
    (restore 52 (word s w (k+1))).testBit i=(s k).code.testBit i := by
  rw [word,Cmd.saved]
  exact code_bit _ _ _ hi

theorem Cmd.grows (c : Cmd) (last : Top w n) : Top (c.next w) (n+52) := by
  have a : c.next w >>> 52=Rotor.Front.evolve w 52 := by
    rw [Cmd.next,same,shift_run,Cmd.unpack]
  have edge := top_run last 52
  rw [←a] at edge
  constructor
  · rw [Nat.add_comm,←Nat.testBit_shiftRight,edge.1]
  intro i hi
  rw [show i=52+(i-52) by omega,←Nat.testBit_shiftRight,edge.2 _ (by omega)]

theorem grows (s : Script) (last : Top w n) (k : Nat) :
    Top (word s w k) (n+52*k) := by
  induction k with
  | zero => exact last
  | succ k ih =>
    rw [word,show n+52*(k+1)=n+52*k+52 by omega]
    exact (s k).grows ih

end Rule30.Quick.Seven.Library.Pulse.Loop
