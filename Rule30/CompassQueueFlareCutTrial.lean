import Rule30.CompassQueueFlareCutLock

/-! The continuously watched alarm and the diagnostic flips are
different orbits. The flip is applied to a copy after the specified
number of ordinary steps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
open Bell.Crest.Scan.Relay
open Pulse (Word)
open Flare.Relay (atStep target Active)

def parity (k : Nat) := decide (k%2=1)
def tap (x : Row) (b : Bool) := run x (lag b)
def gap (b : Bool) := 18-lag b

/-- The pin is a live source bit with a known polarity. On a miss,
the ordinary orbit need only be quiet up to this trial's deadline.
A future trial may trigger it. -/
structure Trial (x : Row) (b : Bool) (w : Word) (k : Nat) : Prop where
  value : (atStep w (3*k+1)).tape.head?=some (!((tap x b (pin b)) ^^ b))
  correct : first (tap x b) (gap b) ↔ target.marked (atStep w (3*k+1))
  success : target.marked (atStep w (3*k+1)) → ¬rings (cut x b)
  miss : ¬target.marked (atStep w (3*k+1)) →
    (∀ j≤gap b, ¬lit (run (tap x b) j)) ∧ first (cut x b) (gap b)

variable {w : Word} {k : Nat} {x : Row} {b : Bool}

theorem trial (a : Contact x (x 12))
    (z : (atStep w (3*k+1)).tape.head?=some (!x 12))
    (r : x 12=false ↔ target.marked (atStep w (3*k+1)))
    (p : target.marked (atStep w (3*k+1)) → PulseAt x 9 b) :
    Trial x b w k := by
  have g := extent b
  have h (s : ¬target.marked (atStep w (3*k+1))) : Contact x true := by
    rwa [show x 12=true by rw [←Bool.not_eq_false];exact mt r.mp s] at a
  have v (s : ¬target.marked (atStep w (3*k+1))) (j : Nat) (l : j≤gap b) :
      ¬lit (run (tap x b) j) := by
    rw [tap,←run_add]
    exact (h s).dark _ (by unfold gap at l;omega)
  constructor
  · rw [tap,read a,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    exact z
  · constructor
    · intro f
      cases e : x 12
      · exact r.mp e
      exact False.elim (v (fun s => Bool.false_ne_true ((r.mpr s).symm.trans e)) _
        (Nat.le_refl _) f.1)
    intro s
    have t := (contact (p s)).lit
    rw [tap,gap]
    constructor
    · rw [←run_add,Nat.add_sub_of_le (by omega)]
      exact t.1
    intro j l
    rw [←run_add]
    exact t.2 _ (by omega)
  · exact fun s => silenced (p s)
  exact fun s => ⟨v s,forced (h s) b⟩

theorem live (f : Form w) (h : Before w (3*k+1)) :
    Trial (scene w (3*k+1)) (parity k) w k := by
  have e := Bell.Crest.Scan.Relay.head f h
  rw [scene,strobe] at e ⊢
  exact trial (Bell.Crest.Scan.Relay.checked f h).2.1 e (Bell.Crest.Scan.Relay.checked f h).2.2 (positive f h)

theorem firstTrial (m i : Nat) (l : i≤m+1) :
    let w := sampleTape m i
    let k := m+1+i
    FirstMark w (3*k+1) ∧
    (∀ j≤k, Trial (scene w (3*j+1)) (parity j) w j) ∧
    ¬rings (cut (scene w (3*k+1)) (parity k)) := by
  have g := (firstChoice m i l).1
  have f : Form (sampleTape m i) := ⟨_,_,_,rfl⟩
  have a (j : Nat) (r : j≤m+1+i) := live f (k:=j) (fun s p => (g.1 _ (by omega)).2)
  exact ⟨g,a,(a _ (Nat.le_refl _)).success g.2⟩

theorem forever (m : Nat) :
    let w := sampleTape m (m+2)
    (∀ i, Active (atStep w i)) ∧ ¬rings (Bell.Crest.Scan.Relay.code.row w) ∧
    ∀ k, Trial (scene w (3*k+1)) (parity k) w k ∧
      first (cut (scene w (3*k+1)) (parity k)) (gap (parity k)) := by
  have g := noChoice m
  have f : Form (sampleTape m (m+2)) := ⟨_,_,_,rfl⟩
  refine ⟨g.1,g.2,fun k => ?_⟩
  have a := live f (k:=k) (fun s _ => (g.1 s).2)
  exact ⟨a,(a.miss (g.1 _).2).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
