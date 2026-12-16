import Rule30.DoubleRelayBobbinTrackSoloDriftClock

/-! The listener learns an arbitrary, independent finite timing word on the same site, one bit at a time. There is no hint of its size. Every initial and generated command is decoded exactly. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Drift
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

/-- z is the earlier one-integer register. r records only the bits
of displacement which have already passed the detector. -/
structure State where
  z : Nat
  r : Nat

def append (p : CTS.Program) (a : State) (x : Bool) : Nat :=
  let n := Single.address a.z
  let b := x ^^ seen p a.r (Origin.prior a.z) (sentinel p n)
  a.r + 2^(3*n)*b.toNat

def update (p : CTS.Program) (f : End.Code) (a : State) (x y : Bool) : State :=
  let r := append p a x
  ⟨gate p (offset p r) f a.z y,r⟩

def memory (p : CTS.Program) (f : End.Code) (C : Column) : Nat → State
  | 0 => ⟨0,0⟩
  | n+1 => update p f (memory p f C n) (C (sentinel p n)) (C (data p n))

def read (p : CTS.Program) (f : End.Code) (C : Column) (n : Nat) :=
  let a := memory p f C n
  (turn p (offset p (append p a (C (sentinel p n)))) f a.z (C (data p n))).1

structure Good (p : CTS.Program) (d : Nat) (w : Word) (n : Nat) (a : State) : Prop where
  valid : Valid p w n a.z
  exact : a.r=d%2^(3*n)

variable {p : CTS.Program} {d n : Nat} {w : Word} {f : End.Code} {a : State}
local notation "C" => seen p d w

theorem extends_iff (b : Allowed d) (v : Good p d w n a) :
    append p a ((C) (sentinel p n))=d%2^(3*(n+1)) := by
  dsimp only [append]
  rw [v.valid.count,v.valid.initial,v.exact,reveal,Nat.mul_succ 3 n,Nat.pow_add,Nat.mod_mul]
  have h := b n
  by_cases r : d/2^(3*n)%2=1
  · rw [decide_eq_true r,Bool.toNat_true]
    congr 2
    omega
  rw [decide_eq_false r,Bool.toNat_false]
  congr 2
  omega

theorem measured (p : CTS.Program) (d n : Nat) (w : Word) :
    let r := d%2^(3*(n+1))
    seen p d w (data p n)=column (field p (offset p r) w) (Solo.date p (offset p r) n) :=
  (low p d n w).trans (shift ..)

variable (b : Allowed d) (h : f.accept w) (live : ∀j,Retry.tape p w j≠[])
include b h live

theorem loaded (n : Nat) : Good p d w n (memory p f C n) := by
  induction n with
  | zero => exact ⟨initial p w,by simp [memory,Nat.mod_one]⟩
  | succ n ih =>
    rw [memory,update]
    rw [extends_iff b ih,measured]
    exact ⟨(clean h ih.valid (live n) _).2,rfl⟩

theorem answer (n : Nat) : some (read p f C n)=(Retry.tape p w n).head? := by
  have u := loaded b h live n
  dsimp only [read]
  rw [extends_iff b u,measured]
  exact (clean h u.valid (live n) _).1

theorem reject_data (n : Nat) (l : w.length≤n) :
    let a := memory p f C n
    (update p f a ((C) (sentinel p n)) (!((C) (data p n)))).z=2 := by
  have u := loaded b h live n
  dsimp only [update]
  rw [extends_iff b u,measured]
  exact reject h u.valid (live n) l _

end Drift

end Rule30.DoubleRelay.Bobbin.Track.Solo
