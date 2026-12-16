import Rule30.QueueDialSoloFilm

/-!
Only the initial Binary age selects a phase. The four lowest
cells of the patch are identical for every input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
open Vote (Bits)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)
open Tower.Sentry.Canal (lay Lower)

def row (v : Bits) := lay 0 0 (code v)
def view (x : Row) : Row := fun i => x (i-Tall.base+5)
def guard (x : Row) (v : Bits) :=
  Common.test (view x) v.b v.c &&
    (List.range 13).all fun i => x (5+↑i)==(upperKey v).testBit i

def low (x : Row) := pack fun i => x (1+↑i)
def strobe (x : Row) := Vote.cube.any fun v => guard x v && accepts v (low x)
def read (x : Row) : Bits := ⟨!x 18,!x 24,x 35⟩
def alarm (x : Row) := strobe x && (read x).result

private theorem walkAdd (x u z : Nat) :
    Ray.walk x (u+z)=Ray.walk (Ray.walk x u) z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.add_succ,Ray.walk,ih,Ray.walk]

private theorem high (t i : Nat) (l : 71≤i) :
    (Ray.walk Tall.seed t).testBit i=false := by
  induction t generalizing i with
  | zero => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : Tall.seed<2^71)
      (Nat.pow_le_pow_right (by decide) l))
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih i l,ih _ (by omega),ih _ (by omega)]
    rfl

theorem seedPhase : Ray.walk Tall.seed shift=initial := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<71
  · have q := Roll.read Tall.top (by decide : Tall.seed<2^71) Tall.tested.1 shift i h
    rw [Tall.top.run] at q
    exact q.trans (calibration.1 ⟨i,h⟩)
  rw [high _ _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by decide : initial<2^71) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

variable (v : Bits)

theorem installed : Fast.Top (row v) 1 (code v) :=
  Tower.Sentry.Canal.upper 0 0 _

theorem width : code v<2^75 ∧ code v%16=8 ∧ code v>>>64=0x6be := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem origin : Fast.Top (row v) 5 (Ray.walk Tall.seed (phase v)) := by
  have q := (installed v).higher 4
  have h : code v>>>4=Ray.walk Tall.seed (phase v) := by
    rw [phase,walkAdd,seedPhase,←encoded,raw,Nat.shiftRight_or_distrib]
    simp
  rw [h] at q
  exact q

theorem align (t : Nat) (i : Int) (h : Tall.base≤i) :
    view (frame (row v) t) i=frame Common.core.x (phase v+t) i := by
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=Tall.base+↑k := ⟨(i-Tall.base).toNat,by omega⟩
  rw [view,show Tall.base+↑k-Tall.base+5=5+↑k by omega,(origin v).run,
    Tall.top.run,walkAdd]

theorem rebase (t : Nat) (i : Int) (h : 5≤i) :
    frame (row v) t i=frame Common.core.x (phase v+t) (Tall.base+(i-5)) := by
  rw [←align _ _ _ (by omega),view,show Tall.base+(i-5)-Tall.base+5=i by omega]

theorem highGuard (w : Bits) (t : Nat) :
    Common.test (view (frame (row v) t)) w.b w.c=
      Common.test (frame Common.core.x (phase v+t)) w.b w.c := by
  apply Bool.eq_iff_iff.mpr
  simp only [Common.test,List.all_eq_true,beq_iff_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [align v t _ (by unfold Tall.base;omega)]

theorem onRay (t : Nat) :
    read (frame (row v) t)=Common.read (frame Common.core.x (phase v+t)) := by
  rw [read,Common.read,rebase _ _ _ (by decide),rebase _ _ _ (by decide),rebase _ _ _ (by decide),
    show Tall.base+(18-5)=Common.pin by unfold Tall.base;omega,
    show Tall.base+(24-5)=Common.pin+6 by unfold Tall.base;omega,
    show Tall.base+(35-5)=Common.pin+17 by unfold Tall.base;omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
