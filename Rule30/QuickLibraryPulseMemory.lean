import Rule30.QuickLibraryPulseProgram
import Rule30.CompassArchive

/-!
Every instruction grows the memory and can be undone from the
result. The control at site zero toggles site eleven at the
next issue. More distant new cells are independent of that bit.
-/
namespace Rule30.Quick.Seven.Library.Pulse
open Plan.Packed
open Watched (Top)
open Rotor.Front (E E_bit evolve)
open Rotor.Front.Pair.Compass.Port.Wake.Archive (shift_run restore restore_eq top_run)

private theorem same (a t : Nat) : Packet.evolve a t=evolve a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [Packet.evolve,ih,evolve];rfl

variable {w n : Nat}

theorem Op.unshift (o : Op) (w : Nat) : join 1 11 o.code w >>> 11=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight]
  simpa [bit,show 11+i-11=i by omega] using
    (join_right (L:=1) (x:=o.code) (y:=w) (n:=11) (j:=0) (i:=11+i) (by omega))

theorem Op.upper (o : Op) (w : Nat) : o.next w >>> 11=evolve w 11 := by
  rw [Op.next,same,shift_run,Op.unshift]

theorem Op.grows (o : Op) (last : Top w n) : Top (o.next w) (n+11) := by
  have edge := top_run last 11
  rw [←o.upper w] at edge
  constructor
  · rw [Nat.add_comm,←Nat.testBit_shiftRight,edge.1]
  intro i hi
  rw [show i=11+(i-11) by omega,←Nat.testBit_shiftRight,edge.2 _ (by omega)]

theorem grows (p : Program) (last : Top w n) (k : Nat) :
    Top (word p w k) (n+11*k) := by
  induction k with
  | zero => exact last
  | succ k ih =>
    rw [word,show n+11*(k+1)=n+11*k+11 by omega]
    exact (p k).grows ih

theorem edge (p : Program) (last : Top w n) (k : Nat) :
    run (start p w) (11*k) ↑(n+11*k)=true ∧
    ∀ i>n+11*k, run (start p w) (11*k) ↑i=false := by
  have e := grows p last k
  exact ⟨(read _ _ _ _).trans e.1,fun i hi => (read _ _ _ _).trans (e.2 i hi)⟩

theorem Op.saved (o : Op) (w : Nat) :
    restore 11 (o.next w)=join 1 11 o.code w := by
  rw [Op.next,same,restore_eq]

/-- The inverse recovers all executed instruction bits, too. -/
theorem instruction (p : Program) (w k i : Nat) (hi : i<11) :
    (restore 11 (word p w (k+1))).testBit i=(p k).code.testBit i := by
  rw [word,Op.saved]
  simpa [bit] using
    (join_left (L:=1) (x:=(p k).code) (y:=word p w k) (j:=0) (by decide) hi)

def rewind : Nat → Nat → Nat
  | 0,y => y
  | k+1,y => rewind k (restore 11 y >>> 11)

theorem recover (p : Program) (w k m : Nat) :
    rewind m (word p w (k+m)) = word p w k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [←Nat.add_assoc,rewind,word,Op.saved,Op.unshift,ih]

/-- Equality above the low bit is preserved and a difference
at that bit is preserved by one step in the moving frame. -/
private theorem toggle {a b : Nat} (h : a >>> 1=b >>> 1) (t : Nat) :
    ((evolve a t).testBit 0 ^^ (evolve b t).testBit 0)=(a.testBit 0 ^^ b.testBit 0) := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    have tail : E a >>> 1=E b >>> 1 := by
      rw [Rotor.Front.Pair.Compass.Port.Wake.Archive.shift_e,
        Rotor.Front.Pair.Compass.Port.Wake.Archive.shift_e,h]
    have u : a.testBit 1=b.testBit 1 := congrArg (fun k => k.testBit 0) h
    have v : a.testBit 2=b.testBit 2 := congrArg (fun k => k.testBit 1) h
    rw [evolve,evolve,ih tail,E_bit,E_bit,u,v]
    simp only [Nat.zero_add]
    cases a.testBit 0 <;> cases b.testBit 0 <;> cases b.testBit 1 <;> cases b.testBit 2 <;> rfl

/-- Each written control has an address in the next word. -/
theorem writes {a b : Nat} (o v : Op) (sameData : a >>> 1=b >>> 1) :
    ((o.next a).testBit 11 ^^ (v.next b).testBit 11)=(a.testBit 0 ^^ b.testBit 0) ∧
    o.next a >>> 12=v.next b >>> 12 := by
  constructor
  · rw [show (11:Nat)=11+0 by omega,←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,
      Op.upper,Op.upper]
    exact toggle sameData _
  rw [show (12:Nat)=11+1 by omega,Nat.shiftRight_add,Nat.shiftRight_add,
    Op.upper,Op.upper,shift_run,shift_run,sameData]

theorem same_control {a b : Op} (e : a.code >>> 1=b.code >>> 1) (w : Nat) :
    a.next w >>> 1=b.next w >>> 1 ∧
    ((a.next w).testBit 0 ^^ (b.next w).testBit 0)=(a.code.testBit 0 ^^ b.code.testBit 0) := by
  have eq : join 1 11 a.code w >>> 1=join 1 11 b.code w >>> 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    have h := congrArg (fun x : Nat => x.testBit i) e
    simp only [Nat.testBit_shiftRight] at h
    simp only [join,Nat.testBit_or,Nat.testBit_and,h]
  rw [Op.next,Op.next,same,same]
  constructor
  · rw [shift_run,shift_run,eq]
  rw [toggle eq]
  simp only [join,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_bit]
  simp

end Rule30.Quick.Seven.Library.Pulse
