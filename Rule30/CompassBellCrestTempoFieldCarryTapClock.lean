import Rule30.CompassBellCrestTempoFieldCarryTapRay

/-! On a previously quiet orbit, toggling either actual raw contact forces
a first missed beat. On an already marked orbit, that beat is too early to undo. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
open Pulse (Word)
open Recur
open Choral


open Peal (atTurn Start)

def missing (r : Nat → Row) (t : Nat) :=
  447663≤t ∧ r t Choral.probe≠r (t-447663) Choral.probe
def firstLoss (r : Nat → Row) (t : Nat) :=
  missing r t ∧ ∀i<t,¬missing r i
def late (n : Nat) (e : Bool) := Choral.contact n+(if e then 742 else 746)

variable {r : Nat → Row} {w : Word} {e f : Bool} {t n k : Nat}

theorem missingAt (h : differs r (run Choral.quiet) t) (l : 447663≤t) :
    firstLoss r t := by
  constructor
  · have u := cadence (t-447663)
    rw [Nat.sub_add_cancel l] at u
    exact ⟨l,fun g => h.2 ((g.trans (h.1 _ (by omega))).trans u.symm)⟩
  intro i a
  rintro ⟨v,q⟩
  apply q
  have u := cadence (i-447663)
  rw [Nat.sub_add_cancel v] at u
  exact (h.1 _ a).trans (u.trans (h.1 _ (by omega)).symm)

theorem timing (n : Nat) (e : Bool) : tick (atTurn n) e=late n e ∧
    447663≤late n e ∧ Choral.onset n<late n e ∧ late n e<Peal.alert n := by
  unfold tick atTurn period travel late Choral.contact Choral.onset Peal.alert
  split <;> omega

theorem fromQuiet (h : e=true ∨ f=true) (n : Nat) :
    firstLoss (trace Choral.quiet (atTurn n) e f) (late n e) := by
  have p := hit Choral.quiet (atTurn n) h
  rw [(timing n e).1] at p
  exact missingAt p (timing n e).2.1

theorem none (x : Row) (k : Nat) (t : Nat) : trace x k false false t=run x t := by
  simp only [trace,Carry.next,Carry.first,Duo.mark,Bool.false_eq_true,↓reduceIte,←run_add]
  split
  · rfl
  split <;> rw [Nat.add_sub_of_le (by omega)]

theorem fromMark (h : Start w n) (e f : Bool) :
    firstLoss (trace (programRow w) (atTurn n) e f) (Choral.onset n) := by
  have d := disruption h
  have g : ∀i≤Choral.onset n,trace (programRow w) (atTurn n) e f i Choral.probe=
      run (programRow w) i Choral.probe := by
    intro i u
    by_cases a : e=true ∨ f=true
    · have t := timing n e
      exact (hit _ _ a).1 _ (by omega)
    have l : e=false ∧ f=false := by cases e <;> cases f <;> simp_all
    rw [l.1,l.2,none]
  exact missingAt ⟨fun i l => (g _ (by omega)).trans (d.before _ l),
    fun q => d.different ((g _ (by omega)).symm.trans q)⟩ (by unfold Choral.onset;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
