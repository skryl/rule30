import Rule30.DoubleRelayBobbinTrackSoloMoorPhase

/-! At a common western edge, the timing aperture first recovers one digit of the edge address. Biasing the data clock by the measured prefix then recovers the true generated head on the second aperture. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date State

open Drift (State)

/-- The register stores z and the already measured low digits of the
common western address. The address can be arbitrarily large. -/
def next (p : CTS.Program) (a : State) (x : Bool) : Nat :=
  let n := Single.address a.z
  let v := Origin.prior a.z
  let marker := x ^^ seen p (bias n v a.r) v (sentinel p n)
  a.r+2^(3*n)*marker.toNat

def station (p : CTS.Program) (a : State) (r : Nat) :=
  offset p (bias (Single.address a.z) (Origin.prior a.z) r)

def update (p : CTS.Program) (f : End.Code) (a : State) (x y : Bool) : State :=
  let r := next p a x
  ⟨gate p (station p a r) f a.z y,r⟩

def memory (p : CTS.Program) (f : End.Code) (C : Column) : Nat → State
  | 0 => ⟨0,0⟩
  | n+1 => update p f (memory p f C n) (C (sentinel p n)) (C (data p n))

def read (p : CTS.Program) (f : End.Code) (C : Column) (n : Nat) :=
  let a := memory p f C n
  (turn p (station p a (next p a (C (sentinel p n)))) f a.z (C (data p n))).1

variable {p : CTS.Program} {w u : Word} {n : Nat} {f : End.Code} {a : State}
local notation "R" => seen p (delay u w) w

theorem marker (h : Fits u w) (v : Drift.Good p (pack u) w n a) :
    next p a ((R) (sentinel p n))=pack u%2^(3*(n+1)) := by
  dsimp only [next]
  rw [v.valid.count,v.valid.initial,v.exact,reveal p h,Nat.mul_succ 3 n,Nat.pow_add,Nat.mod_mul]
  have j := Drift.legal u n
  by_cases r : pack u/2^(3*n)%2=1
  · rw [decide_eq_true r,Bool.toNat_true]
    congr 2
    omega
  rw [decide_eq_false r,Bool.toNat_false]
  congr 2
  omega

theorem measured (h : Fits u w) (v : Drift.Good p (pack u) w n a) :
    let g := station p a (next p a ((R) (sentinel p n)))
    (R) (data p n)=column (field p g w) (Solo.date p g n) := by
  dsimp only [station]
  rw [marker h v,v.valid.count,v.valid.initial,lower p h]
  exact Drift.shift ..

variable (b : Fits u w) (ac : f.accept w) (live : ∀n,Retry.tape p w n≠[])
include b ac live

theorem loaded (n : Nat) : Drift.Good p (pack u) w n (memory p f R n) := by
  induction n with
  | zero => exact ⟨initial p w,by simp [memory,Nat.mod_one]⟩
  | succ n ih =>
    rw [memory,update,measured b ih]
    exact ⟨(clean ac ih.valid (live n) _).2,marker b ih⟩

theorem answer (n : Nat) : some (read p f R n)=(Retry.tape p w n).head? := by
  have v := loaded b ac live n
  dsimp only [read]
  rw [measured b v]
  exact (clean ac v.valid (live n) _).1

theorem reject_data (n : Nat) (l : w.length≤n) :
    let r := memory p f R n
    (update p f r ((R) (sentinel p n)) (!((R) (data p n)))).z=2 := by
  have v := loaded b ac live n
  dsimp only [update]
  rw [measured b v]
  exact reject ac v.valid (live n) l _

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo
