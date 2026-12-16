import Rule30.CopperPianoVeto

/-! Rank enumeration and a single detector for any eight-phase emitter. Only the original tape, fixed program and index enter the finite patch. -/
namespace Rule30.Copper.Piano
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open CopperGuard.Two (hitAt)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

def rank (k : Nat) (u : Word) := 8*(u.length+3+k)
def socket (P : Word) (k : Nat) (u : Word) : Socket :=
  ⟨table P,rank k u,517*2^rank k u-age 0 u,0⟩

def tape := Weave.input
def code (P : Word) (k : Nat) := encoding (socket P k)
def rig (P v : Word) (k : Nat) := socket P k (tape v)
def row (P v : Word) (k : Nat) := board (rig P v k) (tape v)
def ordinal (v : Word) (k : Nat) := rank k (tape v)
def time (P v : Word) (k : Nat) := (rig P v k).time (tape v)
def returns (P v : Word) (k : Nat) :=
  iterateSource CTS.next (initial P v) (ordinal v k)=seed P

/-- After first observing 01, accept a genuine launch in the next 128 ticks, including the observation tick. -/
def together (P v : Word) (k : Nat) := ∃i,recent (row P v k) (time P v k i)

theorem ready (P v : Word) (k : Nat) : Ready (rig P v k) (tape v) := by
  let u := tape v
  have g : age 0 u≤2^rank k u := by
    rw [age,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_trans (Nat.le_of_lt (Verse.bound u (Nat.le_refl _)))
      (Nat.pow_le_pow_right (by decide) (by unfold rank;omega))
  exact Nat.sub_add_cancel (show age 0 u≤517*2^rank k u by omega)

theorem installed (P v : Word) (k : Nat) : (code P k).row (tape v)=row P v k :=
  mounted (tape v) _

theorem phaseZero (v : Word) (k : Nat) : ordinal v k%8=0 := Nat.mul_mod_right 8 _

variable {P v : Word} {H : Prop} (e : Emitter P v H) (k : Nat)
include e

theorem running (i : Nat) : live (rig P v k).prog (tape v) i := fun j _ => e.ongoing j

theorem actual (i : Nat) :
    let q := rig P v k
    let c := Chant.reader q (tape v)
    let x := moving q (tape v) i
    (∀j w,parse c q.width x j w=true ↔ i=j ∧ w=(iterateSource CTS.next (initial P v) i).tape) ∧
      ∃t,0<t ∧ (∀u,Move c (shape (table P)) x u ↔ u=t) ∧
        time P v k i+q.period*t=time P v k (i+1) := physical _ _ i (running e k _)

theorem synchronized (i : Nat) :
    recent (row P v k) (time P v k i) ↔
    i=ordinal v k+1 ∧ (iterateSource CTS.next (initial P v) i).tape=successorWord :=
  synchrony (ready P v k) (resolution _ (P:=P) rfl) (running e k _)

end Rule30.Copper.Piano
