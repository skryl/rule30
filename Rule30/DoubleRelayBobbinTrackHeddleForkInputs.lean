import Rule30.DoubleRelayBobbinTrackHeddleForkPhase

/-! Two ordinary sites on successive ticks. The code below propagates
their actual values or two independent edits through the start of the
next waiting turn. It only uses the 188 operand sites in the finite cone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
open Center.Reverse (word short)
open Ripple (Guard Launch visit fired First)
open Packet
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

open Plan.Packed (join)
open Settle (put)

def left (x : Row) := run x 8 31
def right (x : Row) := run x 9 22
def cut (x : Row) (a : Bool) := put (run x 8) 31 a
def cut' (x : Row) (a b : Bool) := put (Rule30.step (cut x a)) 22 b
def steer (x : Row) (a b : Bool) := run (cut' x a b) 2

/-- The influence cone of the second site excludes the first. -/
theorem unaffected (x : Row) (a : Bool) : Rule30.step (cut x a) 22=right x := rfl

private theorem putSame (x : Row) (j : Int) : put x j (x j)=x := by
  funext i;rw [put];split
  · next h => rw [h]
  rfl

theorem natural (x : Row) : steer x (left x) (right x)=run x 11 := by
  rw [steer,cut',←unaffected x (left x),putSame,cut,left,putSame]
  rfl

theorem singleLeft (x : Row) (a : Bool) :
    steer x a (right x)=run (put (run x 8) 31 a) 3 := by
  rw [steer,cut',←unaffected x a,putSame,cut]
  rfl

theorem singleRight (x : Row) (b : Bool) :
    steer x (left x) b=run (put (run x 9) 22 b) 2 := by
  rw [steer,cut',cut,left,putSame]
  rfl

variable {x : Row} {q : Nat}

theorem ready (h : Ready x) (a b : Bool) : Ready (steer x a b) := by
  have c : Ripple.Agree (run x 8) (cut x a) :=
    fun i l => by rw [cut,put,if_neg (by omega)]
  have d : Ripple.Agree (Rule30.step (cut x a)) (cut' x a b) :=
    fun i l => by rw [cut',put,if_neg (by omega)]
  have y : On (cut x a) 8 := c.on (h.always _)
  have z : On (cut' x a b) 9 := d.on (y.next (by decide))
  exact start.mpr ((z.next (by decide)).next (by decide))

def changeBit (q k : Nat) (b : Bool) := if q.testBit k=b then q else q ^^^ 2^k

private theorem edit {j : Int} {n : Nat} (h : Has x j n q) (k : Nat) (b : Bool) :
    Has (put x (j+k) b) j n (changeBit q k b) := by
  intro i l
  rw [changeBit,put]
  by_cases e : i=k
  · subst i
    rw [if_pos rfl]
    split
    · assumption
    next z =>
      rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl]
      cases h : q.testBit k <;> cases b <;> simp_all
  rw [if_neg (show j+↑i ≠ j+↑k by omega)]
  split
  · exact h i l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]
  exact h i l

def before (q : Nat) := evolve (join 1 11 0x468 q) 8
def after (q : Nat) := evolve (before q) 1
def branch (q : Nat) (a b : Bool) :=
  evolve (changeBit (evolve (changeBit (before q) 32 a) 1) 22 b) 2

private theorem packedHead (h : Ready x) (p : Has x 2 188 q) :
    Has (run x 8) (-1) 183 (before q) := by
  have west : Has x (-9) 11 0x468 := by
    intro i l
    rw [h.west _ (by omega)]
    have f : ∀j : Fin 11,(0x468 : Nat).testBit j.val=
        install (fun _ => false) (-9+↑j.val) := by decide +kernel
    rw [f ⟨i,l⟩]
    simp [install,show (-9+↑i:Int)<2 by omega]
  exact (west.append (m:=188) p).after 8 (by decide)

theorem observe (h : Ready x) (p : Has x 2 188 q) :
    left x=(before q).testBit 32 ∧ right x=(after q).testBit 22 := by
  have f := packedHead h p
  exact ⟨(f 32 (by decide)).symm, (f.after (m:=181) 1 (by decide) 22 (by decide)).symm⟩

theorem changed (h : Ready x) (p : Has x 2 188 q) (a b : Bool) :
    Has (steer x a b) 2 177 (branch q a b) := by
  have f : Has (cut x a) (-1) 183 (changeBit (before q) 32 a) :=
    edit (packedHead h p) 32 a
  have g := f.after (m:=181) 1 (by decide)
  exact (edit g 22 b).after 2 (by decide)

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
