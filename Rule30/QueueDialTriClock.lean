import Rule30.QueueDialTriContact

/-! The three contacts share a fixed physical strobe period. The
launch date is obtained from the elapsed time of the live Queue.
Each board uses the same rewind length and a known starting offset.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Vote (Bits)
open Tower.Sentry.Canal
open Tower.Sentry.Canal.Edge (rewind restored)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def initial (v : Bits) := run (rewind (stage v) (d+81) horizon) (offset v)
def address (v : Bits) := d+71-↑(date v)

variable (v : Bits)

private theorem blank : ∀i>d+81,stage v i=false := by
  intro i h
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=d+71+↑k := ⟨(i-d-71).toNat,by omega⟩
  rw [crest]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x6be<2^11)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem arrive : run (initial v) (date v)=stage v := by
  rw [initial,←run_add,(timing v).1]
  exact (restored (blank v) horizon).1

private theorem finite : Tower.Sentry.Canal.Edge.Finite (initial v) :=
  ⟨_,(restored (blank v) horizon).2 (offset v) (Nat.le.intro (timing v).1)⟩

private theorem walkAdd (x u z : Nat) :
    Ray.walk x (u+z)=Ray.walk (Ray.walk x u) z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.add_succ,Ray.walk,ih,Ray.walk]

private theorem repeats (n : Nat) : Ray.walk 0x6be (16*n)=0x6be := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,walkAdd,ih];decide

theorem header : Fast.Top (initial v) (address v) 0x6be := by
  apply Tower.Sentry.Canal.Edge.recoverTop (t:=date v) (finite v)
  intro i
  rw [frame,arrive,show date v=16*(13*duration v) by unfold date;omega,
    repeats,show address v+↑i+↑(16*(13*duration v):Nat)=d+71+↑i by unfold address date;omega,crest]

theorem landing : Lower (run (initial v) (date v)) (Latch.origin (date v) 0) 8 := by
  rw [arrive]
  have h := Corridor.links (shore v) (offset v+10)
  have g := (timing v).1
  rw [show d-41*↑(offset v+10:Nat)=Latch.origin (date v) 0 by
    unfold d count Latch.origin Latch.distance Tower.Sentry.Canal.site;omega] at h
  exact h.phase (by unfold offset;omega)

theorem west : Lower (initial v) 0 0 := Latch.initial (n:=0) (landing v)

theorem earlier (i : Nat) (h : i≤date v) :
    ¬Watched.alarm.fires (run (initial v) i) := Latch.before (landing v) i h

def base (v : Bits) : Fast.Clock where
  x := initial v
  d := address v
  P := 16
  E := 0
  B j := witness 0 (address v) (2^(4+j))
  H i h := (header v).returns (k:=0) (P:=16) (by decide) i (by omega)
  L j := by
    have q := (west v).changed (address v) (4+j)
    rw [Nat.pow_add] at q ⊢
    exact q

theorem mounted : Binary.Loaded (base v) machine := by
  have q : (List.ofFn fun i : Fin (Fast.raw machine).length =>
      (0x6be:Nat).testBit i.val)=Fast.raw machine := by decide +kernel
  apply Eq.trans _ q
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact header v i.val

def clock (v : Bits) := Shift.clock (base v) 0 0 13 (by decide) (Binary.age 0 (tape v))

theorem loaded : Binary.Loaded (clock v) machine :=
  Shift.loaded _ _ _ _ _ _ (mounted v)

theorem raw : (clock v).x=initial v ∧ (clock v).P=208 ∧
    (clock v).P*duration v=date v := by
  simp only [clock,Shift.clock,base,Nat.mul_zero,run,Shift.scale,Nat.pow_zero,Nat.one_mul]
  exact ⟨True.intro,True.intro,rfl⟩

private theorem commute (x : Row) (u z : Nat) :
    run (frame x z) u=frame (run x u) z := by
  funext i
  rw [frame,←run_add]
  have a := congrFun (Ruler.add x z u).symm (i-↑u)
  rw [frame,Int.sub_add_cancel,frame,
      show i-↑u+↑(z+u:Nat)=i+↑z by omega,Nat.add_comm z] at a
  exact a

private theorem locate (j k : Nat)
    (check : Ray.walk (code v >>> k) (16*2^j)=(code v >>> k) ^^^ 1) :
    (clock v).tap j+↑(date v)=d+1+↑k := by
  have h : Rightmost (frame (initial v) (16*2^j)) (initial v)
      ((base v).tap j) := (base v).change _
  have p := h.after (date v)
  rw [commute,arrive] at p
  rw [clock,Shift.tap,Nat.zero_add,Nat.mul_zero,Int.natCast_zero,Int.add_zero]
  exact p.unique (((installed v).higher k).changed check)

theorem taps :
    (clock v).tap 9+↑(date v)=d+41 ∧
    (clock v).tap 14+↑(date v)=d+30 ∧
    (clock v).tap 17+↑(date v)=d+24 := by
  have u := locate v 9 40 (high v)
  have w := locate v 14 29 (mid v)
  have z := locate v 17 23 (low v)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
