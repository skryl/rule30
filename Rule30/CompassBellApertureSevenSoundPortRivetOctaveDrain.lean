import Rule30.CompassBellApertureSevenSoundPortRivetOctaveGate

/-! A variable number of generated zero deletions changes the
phase of the sentinel. It writes a single bit. In either possible
phase, the following command empties on zero and loops on one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

def phase (w : Word) := if Rail.odd w then 6 else 2
def answer (w : Word) (d : Bool) := cfg (phase w+1) [d]
def turn (w : Word) (i : Nat) := finish w+8*i

variable {w : Word} {i k j r : Nat}

theorem dropOne (k n : Nat) :
    CTS.next (cfg k (List.replicate (n+1) false++[true]))=
      cfg (k+1) (List.replicate n false++[true]) := by
  change CTS.Config.mk ⟨(k%8+1)%8,_⟩ (List.replicate n false++[true])=_
  simp [cfg,Nat.mod_add_mod]

theorem drain (w : Word) (l : j≤count w) :
    current w (batch w.length+j)=cfg (2+j) (List.replicate (count w-j) false++[true]) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,(rear w).2.2,third,zeros,Nat.sub_zero];rfl
  | succ j ih =>
    rw [←Nat.add_assoc,add _ _ 1,ih (by omega),show count w-j=count w-(j+1)+1 by omega]
    exact dropOne _ _

theorem arrives (w : Word) : current w (signal w)=cfg (phase w) [true] := by
  rw [signal,drain _ (by omega),Nat.sub_self]
  have e : (2+count w)%8=phase w%8 := by
    simp only [count,phase,Rail.odd,decide_eq_true_eq];split <;> omega
  rw [cfg,cfg];congr 1;exact Fin.ext e

theorem singleton (w : Word) : current w (signal w+1)=answer w (datum w) := by
  rw [add,arrives,answer,datum,phase]
  cases Rail.odd w <;> rfl

theorem action (w : Word) (d : Bool) :
    CTS.next (answer w d)=cfg (phase w+2) (if d then loop else []) := by
  unfold answer phase
  cases Rail.odd w <;> cases d <;> rfl

theorem repeats (w : Word) (j : Nat) :
    iterateSource CTS.next (answer w true) (1+8*j)=cfg (phase w+2) loop := by
  induction j with
  | zero => exact action w true
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Flare.Focus.Path.plus,ih,phase]
    cases Rail.odd w <;> rfl

theorem after (w : Word) :
    current w (finish w)=cfg (phase w+2) (if datum w then loop else []) := by
  rw [finish,show signal w+2=signal w+1+1 by omega,add _ _ 1,singleton]
  exact action _ _

theorem cycleStart (h : Rail.odd w=false) (j : Nat) :
    current w (turn w j)=cfg (phase w+2) loop := by
  rw [turn,finish,show signal w+2+8*j=signal w+1+(1+8*j) by omega,
    add _ _ (1+8*j),singleton,datum,h]
  exact repeats _ _

theorem cycle (h : Rail.odd w=false) (j : Nat) (l : r<8) :
    (current w (turn w j+r)).tape=loop.drop r := by
  rw [add,cycleStart h,phase,h]
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 by omega with
    e|e|e|e|e|e|e|e <;> rw [e] <;> rfl

theorem persists (h : CTS.halted (current w i)) (l : i≤k) : CTS.halted (current w k) := by
  obtain ⟨u,rfl⟩ : ∃u : Nat,k=i+u := ⟨k-i,by omega⟩
  induction u with
  | zero => exact h
  | succ u ih =>
    rw [←Nat.add_assoc,add _ _ 1]
    change CTS.halted (CTS.next _)
    unfold CTS.next
    rw [show (current w (i+u)).tape=[] from ih (by omega)]
    exact ih (by omega)

theorem early (w : Word) (l : i<finish w) : ¬CTS.halted (current w i) := by
  intro e
  have h := persists e (k:=signal w+1) (by unfold finish at l;omega)
  rw [singleton] at h
  contradiction

theorem terminal (h : Rail.odd w=true) :
    CTS.halted (current w (finish w)) ∧ ∀i<finish w,¬CTS.halted (current w i) := by
  refine ⟨?_,fun _ l=>early _ l⟩
  rw [after,datum,h];rfl

theorem immortal (h : Rail.odd w=false) (i : Nat) : ¬CTS.halted (current w i) := by
  intro e
  have g := persists e (k:=turn w i) (by unfold turn;omega)
  rw [cycleStart h] at g
  contradiction

theorem outcome (w : Word) : halt w ↔ Rail.odd w=true := by
  constructor
  · rintro ⟨i,q⟩
    cases h : Rail.odd w
    · exact False.elim (immortal h _ q)
    rfl
  exact fun h=>⟨_,(terminal h).1⟩

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
