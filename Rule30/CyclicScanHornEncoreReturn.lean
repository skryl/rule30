import Rule30.CyclicScanHornEncoreEntry

/-! Both choices give the full western continuation, every subsequent physical FIFO head, both sensors, and another two-directional contact at any later source cycle. -/
namespace Rule30.CyclicScan.Horn.Encore
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Refeed
set_option Elab.async false

variable {x y : Row} {p q r s j : Nat} {a : Bool}

theorem bridge (p q r : Nat) (a : Bool) :
    state (feed p q) 0 (initial a true) (4*turnAt p q r+2)=portPhase (!a) := by
  rw [state,state,Nat.zero_add,Nat.zero_add,programStep,select,probe,loop]
  cases a <;> decide +kernel

theorem Pin.future (g : Pin x p q r a) (h : turnAt p q r<j) :
    Aligned (run x (tick j-time p q r)) (feed p q) (4*j) (label p q a true j) := by
  obtain ⟨m,d⟩ := Nat.exists_eq_add_of_le (show 4*turnAt p q r+2≤4*j by omega)
  have v := Program.combine (feed p q) 0 (initial a true) (4*turnAt p q r+2) m
  rw [Nat.zero_add,bridge,←d,programStep] at v
  have u := g.aligned.after m
  rw [orbit,←v,←d,show period*m=tick j-time p q r by unfold time tick period;omega] at u
  exact u

theorem Pin.again (g : Pin x p q r a) (h : r<s) :
    Pin (run x (time p q s-time p q r)) p q s a := by
  have l : turnAt p q r<turnAt p q s := by unfold turnAt;omega
  have z := g.future l
  rw [select] at z
  rw [show time p q s-time p q r=tick (turnAt p q s)-time p q r+2*period by
    unfold time tick period;omega,run_add]
  exact contact z

theorem Pin.display (g : Pin x p q r a) (h : turnAt p q r<j) :
    rawHead (run x (tick j-time p q r)) p q j=bits (head (line p q a true j)) := by
  have u := ready p q a true
  rw [identical (g.future h) (u.here _)]
  exact u.word _

theorem Pin.sensors (g : Pin x p q r a) (m : Ready y p q a true) {t : Nat}
    (h : time p q r≤t) :
    run x (t-time p q r) sensor=run y t sensor ∧
    (detector.fires (run x (t-time p q r)) ↔ detector.fires (run y t)) := by
  have d := (stock m r).aligned
  rw [Seven.commonTrace g.aligned d,Seven.commonDetector g.aligned d,←run_add,Nat.add_sub_of_le h]
  exact ⟨rfl,Iff.rfl⟩

end Rule30.CyclicScan.Horn.Encore
