import Rule30.CopperChimePlate

/-! One phase guard for trials at arbitrary commanded offsets. The first 01 disarms the observer. In the selected offset-six subfamily even the unguarded alarm is exact. -/
namespace Rule30.Copper.Chime
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
open CopperGuard.Two (hitAt)
variable (i : Nat)
local notation "q" => socket p w i
local notation "v" => input w
def Report (z : Row) := ∃ t, Watched.Control.First z t ∧ t%13=7

theorem distinct {z : Row} {t s : Nat}
    (a : Watched.Control.First z t) (b : Watched.Control.First z s) : t=s := by
  rcases Nat.lt_trichotomy t s with l|e|l
  · exact False.elim (b.2 _ l a.1)
  · exact e
  exact False.elim (a.2 _ l b.1)

theorem exactFirst : Report (x p w i) ↔ Flagged p w i := by
  constructor
  · rintro ⟨t,e,g⟩
    have l : head p w i=false := by
      cases a : head p w i with
      | false => rfl
      | true => exact False.elim (never p w i a t e.1)
    have y := Nat.pos_of_ne_zero (show i≠0 by intro r;subst i;exact (by decide : true≠false) l)
    have d := (arrival p w i).mp (by rw [←distinct e (first p w i l)];exact g)
    apply (slotTest p w i).mp
    have b := balance p w i
    have z := boot w
    have c : elapsed p w i%13=0 := (product _ _ (notZero (q).power)).mp d
    exact ⟨y,by omega⟩
  intro h
  have e : head p w i=false :=
    (latch p w i).symm.trans ((q).contact (meets p w h))
  have g := (registration p w i).mpr h
  exact ⟨_,first p w i e,(arrival p w i).mpr g.2⟩

theorem emphasis (j : Nat) : head p w (command j)=false ↔ Prism.Mark p w j := by
  rcases stage p w j with ⟨e,h⟩|a
  · have z : tape p w (command j)=[] := by
      rw [tape,show command j=block j+6 by unfold command block;omega,
        transition,Siren.freeze h];exact h
    rw [head,z,Prism.Mark,e];simp
  by_cases b : Prism.stream p w j=[]
  · rw [b] at a
    have h : halted (packet p j []) := rfl
    have z : tape p w (command j)=[] := by
      rw [tape,show command j=block j+6 by unfold command block;omega,
        transition,a,Siren.freeze h];exact h
    rw [head,z,Prism.Mark,b];simp
  cases e : Prism.stream p w j with
  | nil => contradiction
  | cons c z =>
    rw [head,atPin p w e,Prism.Mark,e]
    cases c with
    | none => simp [bridge]
    | some d => cases d <;> simp [bridge]

theorem localAlarm (j : Nat) :
    Watched.alarm.eventually (x p w (command j)) ↔ Prism.Mark p w j := by
  rw [←emphasis]
  cases h : head p w (command j) with
  | false => exact iff_of_true ⟨_,(first p w _ h).1⟩ rfl
  | true => exact iff_of_false (fun ⟨t,e⟩ => never p w _ h t e) (by decide)

theorem honest (h : Report (x p w i)) : Prism.Yes p w := by
  obtain ⟨j,_,a⟩ := (exactFirst p w i).mp h
  exact Prism.honest p w a

end Rule30.Copper.Chime
