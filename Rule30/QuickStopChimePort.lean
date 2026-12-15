import Rule30.QuickStopChimeOutcome

/-! On the physical path and on the rescued copy the same
generated 11 is accepted. The western runs after tick 110
certify every later break and the exact precursor. -/
namespace Rule30.Quick.Stop.Free.Port.Chime
open Rotor.Front.Pair.Compass.Queue.Binary (Report)
open Port.Queue (Stable)

variable (w : Bool) (q : Digits)
set_option maxRecDepth 5000

theorem seen :
    Look.flag (middle w q) (date w-153) ↔ q=both := by
  have l : 153≤date w := by cases w <;> decide
  have a := (joined w q).1
  rw [Look.alarm a,show date w-153+43=date w-110 by omega]
  constructor
  · rintro ⟨_,g⟩
    by_cases h : q=both
    · exact h
    have v := g.2.2.2.2.2
    rw [cold w q h,show idle (date w-110)=false by cases w <;> decide] at v
    exact False.elim (Bool.false_ne_true v)
  rintro rfl
  exact ⟨by cases w <;> decide,
    (((joined w both).1.break_at (positive w).1).2.1 _).mpr (positive w).2.1.symm⟩

theorem receipt (u : Nat) :
    Look.flag (middle w q) u ↔ q=both ∧ 110+u+43=date w := by
  rw [Look.alarm (joined w q).1]
  by_cases h : q=both
  · subst q
    have e := positive w
    rw [((joined w both).1.break_at e.1).2.1,e.2.1]
    have z : 186≤date w := by cases w <;> decide
    exact ⟨fun v => ⟨rfl,by omega⟩,fun v => ⟨by omega,by omega⟩⟩
  refine iff_of_false ?_ (fun g => h g.1)
  rintro ⟨_,g⟩
  have a := (joined w q).1
  have v := a.armed.exact_stop.2.2.1.mp ⟨_,g⟩
  have y := cold w q h
  exact a.armed.exact_stop.1.mpr v ⟨0,fun i _ => by rw [y,y,period]⟩

theorem port :
    operand (history w both (date w-32))=code w ∧
    (history w both (date w-43) 25=w) ∧
    Look.sign (history w both (date w-43))=true ∧
    ∀ r : Fin 8,run (Look.put (history w both (date w-43)) r) 43 3=decide (r.val=4) := by
  have h := (seen w both).mpr rfl
  have a := (joined w both).1
  have y := (Look.states a h).2.2.1
  rw [show date w-32=110+11*count w both by cases w <;> decide,
      show date w-43=110+(date w-153) by cases w <;> decide,future,future]
  have g := (positive w).2.2
  rw [show date w-153+11=11*count w both by cases w <;> decide,g] at y
  refine ⟨g,?_,h.2,Look.truth a h⟩
  have e : ∀ b v : Bool,code b=(if v then 125 else 39) → v=b := by decide
  exact e _ _ y

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem running :
    First (issued (start true)) 60 ∧ arrival (start true) 60=692 := by
  have y : clear (load true) 60=true ∧ choose (sample (Port.raw (load true) 60))=2 :=
    by decide +kernel
  have a := ready true
  refine ⟨a.positive (w:=27) (east _ _) (by decide) y.1 (by rw [y.2];decide),?_⟩
  rw [arrival,choice,delay,a.prefix (w:=27) (east _ _) (by decide) y.1 (Nat.le_refl _),y.2]

theorem loss :
    (∀ t<692,run (start true) t 3=idle t) ∧
    (∀ t,reports (start true) t ↔ t=692) ∧
    (∀ t,692≤t → ∃ d,d<34 ∧ run (start true) (t+d) 3≠run (start true) (t+d+11) 3) := by
  rw [←running.2]
  exact (ready true).break_at running.1

theorem warning (b : Bool) (t : Nat) :
    Look.flag (start b) t ↔ Report (clock b) [0,2,3] 1 1 0 ∧ t=649 := by
  rw [Look.alarm (ready b),(first b).2]
  cases b
  · refine iff_of_false ?_ (fun h => Bool.false_ne_true h.1)
    rintro ⟨_,g⟩
    have a := (ready false).armed
    have v := a.exact_stop.2.2.1.mp ⟨_,g⟩
    exact a.exact_stop.1.mpr v ⟨0,fun i _ => by rw [negative,negative,period]⟩
  rw [loss.2.1]
  exact ⟨fun v => ⟨rfl,by omega⟩,fun v => ⟨by omega,by omega⟩⟩

theorem direct :
    Look.flag (start true) 649 ∧ operand (run (start true) 660)=39 ∧
    run (start true) 649 25=false ∧
    ∀ r : Fin 8,run (Look.put (run (start true) 649) r) 43 3=decide (r.val=4) := by
  have g := port false
  simp only [ordinary,show date false-32=660 by decide,show date false-43=649 by decide] at g
  exact ⟨(warning _ _).mpr ⟨(first _).2.mpr rfl,rfl⟩,g.1,g.2.1,g.2.2.2⟩

end Rule30.Quick.Stop.Free.Port.Chime
