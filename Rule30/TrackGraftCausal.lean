import Rule30.TrackGraftCommands

/-! Every high in a live X record has a later Y contact. Both
highs of a Y record which appends 01 have separate children. The
measurements on the unmodified row and on the comparison row are
listed together. No comparisons enter the operation of the array. -/
namespace Rule30.TrackGraft
open TrackBrake (clock stop watch cut)
set_option Elab.async false

variable {d i k : Nat} {w : Data} {p : Pair}

def fault (x : Row) (z : Int) (k : Nat) :=
  watch (cut (run x (clock k)) (z-clock k)) (z-clock k) 84

theorem initial_effect (d : Nat) (e : w[i]?=some p) :
    let x := load d w
    let z := place d i p.1.toNat
    watch x z (clock 0)=(true,true,false) ∧
    watch x z (clock 1)=(true,false,true) ∧ fault x z 0=(false,false,false) := by
  have h : TrackBrake.Zone (load d w) (place d i p.1.toNat) (stop d) true 0 := by
    have a := (locations d e).1
    have b := (locations d e).2.1
    cases q : p.1
    · rw [q] at a;exact a
    rw [q] at b;exact b
  exact h.intervention (k:=0) (by unfold stop clock;omega) (by decide)

theorem low_effect (e : w[i]?=some p) (b : p.2=false) (l : k≤d) (u : k≤width d i) :
    let x := load d w
    let z := place d i 2
    watch x z (clock (2*k))=(true,true,false) ∧
    watch x z (clock (2*k+1))=(true,false,true) ∧ fault x z (2*k)=(false,false,false) ∧
    (k<width d i → watch x z (clock (2*k+2))=(true,true,false) ∧
      fault x z (2*k+1)=(false,false,false)) ∧
    (k=width d i → watch x z (clock (2*k+2))=(false,false,false)) := by
  have h := (locations d e).2.2.1
  rw [b,Bool.not_false] at h
  have a := h.intervention (k:=2*k) (by unfold stop clock;omega) (by omega)
  rw [show TrackBrake.phase (2*k)=false by simp [TrackBrake.phase],
      show TrackBrake.phase (2*k+1)=true by simp [TrackBrake.phase]] at a
  refine ⟨a.1,a.2.1,a.2.2,?_,?_⟩
  · intro r
    have c := h.intervention (k:=2*k+1) (by unfold stop clock;omega) (by omega)
    rw [show TrackBrake.phase (2*k+1+1)=false by unfold TrackBrake.phase;rw [decide_eq_false (by omega)]] at c
    exact c.2
  intro r
  rw [h.observe (by unfold stop clock;omega),TrackBrake.pulse,decide_eq_false (by omega)]
  rfl

theorem handoff (e : w[i]?=some p) (b : p.2=true) (l : k≤d) :
    let x := load d w
    let z := place d i 3
    let t := clock (2*k)
    let a := t+84
    let n := t+168
    spot x z t 0=true ∧ spot x z a 0=true ∧ spot x z a 3=true ∧
    spot x z n 0=true ∧ spot x z n 46=true ∧
    test x z t 0 0=false ∧ test x z t 0 3=false ∧
    test x z a 0 0=false ∧ test x z a 3 46=false ∧
    (0<k → spot x z t 46=true ∧ spot x z a 138=true ∧ test x z t 46 138=false) := by
  have h := (locations d e).2.2.2.1
  rw [b] at h
  exact h.feed (k:=k) (by unfold stop clock;omega)

theorem startup (d : Nat) (e : w[i]?=some p) :
    let x := load d w
    let z := place d i 3
    spot x z 51 46=false ∧ spot x z 135 138=false ∧ spot x z 219 46=p.2 ∧
    (1≤d → spot x z 303 138=p.2) := by
  have h := (locations d e).2.2.2.1
  have r := panels p.2 0
  have a := panels p.2 1
  dsimp only
  rw [show 51=clock 0 by decide,show 135=clock 1 by decide,show 219=clock 2 by decide,show 303=clock 3 by decide]
  rw [h.bit (k:=0) (by unfold stop clock;omega) 46 (by decide),
      h.bit (k:=1) (by unfold stop clock;omega) 138 (by decide),
      h.bit (k:=2) (by unfold stop clock;omega) 46 (by decide)]
  refine ⟨by simpa using r.2.1,by simpa using r.2.2.2.2,by simpa using a.2.1,?_⟩
  intro u
  rw [h.bit (k:=3) (by unfold stop clock;omega) 138 (by decide)]
  simpa using a.2.2.2.2

end Rule30.TrackGraft
