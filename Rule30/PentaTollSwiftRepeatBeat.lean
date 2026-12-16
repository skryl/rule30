import Rule30.PentaTollSwiftRepeatTrace

/-! A fixed clock read directly from the raw column at −5590.
Thirty-two samples suffice to synchronize *every* ordinary turn.
One more bit is high on normal turns and low on reports. No
external phase or other cell is used, even to find the first beat. -/
namespace Rule30.Penta.Toll.Swift.Port
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
open Rule30.Two.Feedback.Five (State)
open Rotor.Front.Pair.Compass (stock bit)
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

def edge (m : Film) (t : Nat) :=
  m t (-5590)=false ∧ ∀j : Fin 31,m (t+(70+probe j)) (-5590)=true
def pulse (m : Film) (t : Nat) := edge m t ∧ m (t+396) (-5590)=true
def missing (m : Film) (t : Nat) := edge m t ∧ m (t+396) (-5590)=false
def base (k : Nat) := period*k+11165

private def early (j : Fin 7) : Fin 31 := ⟨j.val+1,by omega⟩

private theorem range (j : Fin 7) : 604≤probe (early j) ∧ probe (early j)≤4021 := by
  decide +revert +kernel

private theorem test : ∀s : Fin 101,
    (∀j : Fin 7,beat 1 (s.val+probe (early j))=true) → s.val=0 := by
  decide +kernel

variable {k t : Nat} {m : Film} {v : Nat → State}

private theorem Trace.phase (h : Trace m v) (e : edge m t)
    (a : anchor k≤t+170) (b : t≤anchor k+396) :
    (t+171-anchor k)%101=0 := by
  let s : Fin 101 := ⟨(t+171-anchor k)%101,by omega⟩
  have g : s.val=(t+171-anchor k)%101 := rfl
  apply test s
  intro j
  have u := range j
  let q := t+70+probe (early j)-anchor k
  have l : anchor k+q=t+(70+probe (early j)) := by unfold q;omega
  have z := e.2 (early j)
  rw [←l,h.hears _ _ (by unfold q;omega),beat,if_neg (by unfold q;omega)] at z
  rw [beat,if_neg (by omega),←z,stock,stock]
  exact bit.same (by unfold q;omega)

theorem Trace.before (h : Trace m v) (e : edge m t)
    (a : t+70<anchor k) (l : anchor k≤t+70+17745) : False := by
  let d := anchor k-(t+70)
  have q : t+70+d=anchor k := by unfold d;omega
  by_cases b : d<101
  · have w := h.phase e (k:=k) (by omega) (by omega)
    omega
  let j : Fin 31 := ⟨(d-101)/570,by omega⟩
  have r : j.val=(d-101)/570 := rfl
  have u := (highs j).1
  let z := 965+probe j-d
  have o : 325≤z ∧ z≤905 := by unfold z probe;omega
  have p := h.blank k o.1 o.2
  rw [show depart k+z=t+(70+probe j) by unfold anchor at q;unfold depart z;omega,e.2] at p
  contradiction

theorem Trace.after (h : Trace m v) (e : edge m t)
    (a : anchor k≤t+70) (b : t+70≤anchor k+51791) : t=base k := by
  by_cases c : t<anchor k
  · have w := h.phase e (k:=k) (by omega) (by omega)
    unfold anchor base at *
    omega
  let d := t-anchor k
  have r : anchor k+d=t := by unfold d;omega
  have l : t≠anchor k+326 := by
    intro q
    have w := h.phase e (k:=k) (by omega) (by omega)
    omega
  have x := e.1
  have y := e.2 0
  rw [show 70+probe 0=101 by decide,←r,Nat.add_assoc,h.hears _ _ (by omega)] at y
  rw [←r,h.hears _ _ (by omega),beat,if_neg (by omega)] at x
  rw [beat] at y
  split at y
  · exact False.elim (Bool.false_ne_true y)
  have z : stock (99+(d+101)) (-60-↑(d+101:Nat))=stock (99+d) (-60-↑d) := by
    rw [stock,stock]
    exact bit.same (by omega)
  exact False.elim (Bool.false_ne_true (x.symm.trans (z.symm.trans y)))

theorem Trace.clock (h : Trace m v) (t : Nat) :
    edge m t ↔ ∃k,t=base k := by
  constructor
  · intro e
    have l : 11235≤t+70 := by
      apply Decidable.byContradiction
      intro q
      exact h.before e (k:=0) (by unfold anchor;omega) (by unfold anchor;omega)
    let k := (t+70-11235)/period
    have a : anchor k≤t+70 ∧ t+70<anchor (k+1) := by unfold k anchor period;omega
    have b : t+70≤anchor k+51791 := by
      apply Decidable.byContradiction
      intro q
      exact h.before e a.2 (by unfold anchor period at *;omega)
    exact ⟨k,h.after e a.1 b⟩
  rintro ⟨k,rfl⟩
  constructor
  · rw [show base k=depart k+895 by unfold base depart;omega]
    exact h.blank _ (by decide) (by decide)
  intro j
  obtain ⟨l,b⟩ := highs j
  have z : probe j≠326 := by unfold probe;omega
  rw [show base k+(70+probe j)=anchor k+probe j by unfold base anchor;omega,
    h.hears _ _ (by unfold probe;omega),beat,if_neg (by omega)]
  rwa [beat,if_neg (by omega)] at b

theorem Trace.level (h : Trace m v) (k : Nat) :
    m (base k+396) (-5590)=decide (v k≠2) := by
  rw [show base k+396=anchor k+326 by unfold base anchor;omega,h.hears _ _ (by decide)]
  exact (by decide : ∀a : State,beat (label (seat a)) 326=decide (a≠2)) _

theorem Trace.sound (h : Trace m v) (t : Nat) :
    pulse m t ↔ ∃k,t=base k ∧ v k≠2 := by
  rw [pulse,h.clock]
  constructor
  · rintro ⟨⟨k,rfl⟩,b⟩
    exact ⟨k,rfl,by simpa [h.level] using b⟩
  rintro ⟨k,rfl,b⟩
  exact ⟨⟨k,rfl⟩,by simp [h.level,b]⟩

theorem Trace.interruption (h : Trace m v) (t : Nat) :
    missing m t ↔ sparse m (t+70) := by
  rw [missing,h.clock,h.taps]
  constructor
  · rintro ⟨⟨k,rfl⟩,b⟩
    exact ⟨k,by unfold anchor base;omega,by simpa [h.level] using b⟩
  rintro ⟨k,b,z⟩
  rw [show t=base k by unfold anchor base at *;omega]
  exact ⟨⟨k,rfl⟩,by simp [h.level,z]⟩

end Rule30.Penta.Toll.Swift.Port
