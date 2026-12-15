import Rule30.CompassBellApertureSevenSoundPortDuoGate

/-!
Interventions run on separate copies. Each specified flip vetoes
the break forever, with the original 13-beat phase preserved.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open Canal (Lower)

def Regular (y : Row) (t : Nat) :=
  (∀u,face (run y u)=beat (t+u)) ∧ ¬alarmBit.eventually y ∧ ¬Watched.alarm.eventually y

def Veto (x : Row) (t : Nat) (p : Int) :=
  Regular (flipCell (run x t) p) t ∧
  (∀v,alarmBit.eventually (Tower.trial (run x t) p v) ↔ v=run x t p)

variable {x : Row} {t d u i z : Nat}

theorem regular (e : Lower x 0 t) (h : Canal.Off x 0) : Regular x t := by
  have q (k : Nat) : Lower (run x k) 0 (t+k) := by
    induction k with
    | zero => exact e
    | succ k ih => exact ih.next (h 0 k)
  exact ⟨fun k=>normal (q k),fun ⟨k,p⟩=>Sound.silent (q k) p,Canal.absent (n:=0) h⟩

def checkFlip (i d t z : Nat) := Canal.inspect Canal.sleeps d t (z ^^^ 2^i)

theorem mute (h : Canal.inspect (checkFlip i d) t 0 z=true) :
    Regular (flipCell (run (Canal.lay 0 0 z) t) (0+1+↑i)) t := by
  obtain ⟨_,w,o,f⟩ := Canal.inspected h 0
  rw [f,Canal.complement,Nat.zero_add]
  rw [Nat.zero_add] at o
  exact regular (Canal.lower _ _ _) (Canal.silent (k:=d) o _)

theorem veto {p : Int} (h : Break x u) (l : t≤u)
    (e : Regular (flipCell (run x t) p) t) : Veto x t p := by
  refine ⟨e,?_⟩
  intro v
  by_cases g : v=run x t p
  · rw [g,Tower.identity]
    refine iff_of_true ⟨u-t,?_⟩ rfl
    rw [←run_add,Nat.add_sub_of_le l]
    exact h.first.1
  have q : v=(!(run x t p)) := by cases v <;> cases r : run x t p <;> simp_all
  exact iff_of_false (by rw [q];exact e.2.1) g

def position (a : Bool) : Int := 1+↑(ray a)+↑(time a)

variable (a : Bool)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000
set_option Elab.async false

theorem terminalVeto : Veto (physical a false) (time a) (position a) := by
  apply veto (deliver a).2.2.2.2 (by cases a <;> decide)
  cases a
  · exact mute (i:=31) (d:=150) (t:=6) (z:=payload false false) (by decide +kernel)
  exact mute (i:=132) (d:=406) (t:=114) (z:=payload true false) (by decide +kernel)

theorem childVeto : Veto (physical true false) 66 93 :=
  veto (deliver true).2.2.2.2 (by decide)
    (mute (i:=92) (d:=350) (t:=66) (z:=payload true false) (by decide +kernel))

theorem localVeto :
    Veto (physical true false) 706 5 ∧ Veto (physical true false) 706 6 :=
  ⟨veto (deliver true).2.2.2.2 (by decide)
    (mute (i:=4) (d:=9) (t:=706) (z:=payload true false) (by decide +kernel)),
  veto (deliver true).2.2.2.2 (by decide)
    (mute (i:=5) (d:=9) (t:=706) (z:=payload true false) (by decide +kernel))⟩

theorem earlyVeto : Veto (physical true false) 6 32 :=
  veto (deliver true).2.2.2.2 (by decide)
    (mute (i:=31) (d:=124) (t:=6) (z:=payload true false) (by decide +kernel))

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
