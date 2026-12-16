import Rule30.TrackRayPort

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

def delay (j : Nat) := (depth (j+1)-1)/2
def lane (j : Nat) := depth (j+1)-2*delay j
def carrier (j : Nat) := decide (lane j=1)
def site (u : Word) (t j : Nat) := tip u t-↑(depth (j+1))+↑(delay j)

theorem geometry (j : Nat) :
    0<delay j ∧ delay j≤2*2^j ∧ j+1≤2*delay j+1 ∧
    (lane j=1 ∨ lane j=2) ∧ depth (j+1)=2*delay j+lane j := by
  have := ample j
  have := deep (j+1)
  have g := near (j+1)
  rw [Nat.pow_succ] at g
  unfold lane delay;omega

variable {u : Word} {t j : Nat}

theorem markedBit (e : depth (j+1)≤length u t) :
    run (encode u) t (tip u t-↑(depth (j+1)))=decide (length u t=depth (j+1)) := by
  have g := marked u t
  have k := ample j
  by_cases l : length u t=depth (j+1)
  · rw [decide_eq_true l,←l]
    have d := g.1
    dsimp only at d
    rw [show TrackBeacon.pair (tip u t-↑(length u t)-tip u t)=false from
        decide_eq_false (by omega)] at d
    cases z : run (encode u) t (tip u t-↑(length u t)) <;> simp_all
  rw [g.2 _ (by omega),decide_eq_false l]
  exact decide_eq_false (by omega)

/-- The carrier rail starts at the first or second site west
of the tip. Its polarity depends only on the chosen front rank. -/
theorem meet (e : depth (j+1)≤length u t) :
    Contact (run (encode u) t) (site u t j) (delay j)
      (decide (length u t=depth (j+1))) (carrier j) := by
  obtain ⟨l,_,_,a,b⟩ := geometry j
  have g := marked u t
  have k := ample j
  have f : Gap (run (encode u) t) (site u t j) (delay j) := by
    intro i y z
    unfold site at y z
    rw [g.2 _ (by omega)]
    exact decide_eq_false (by omega)
  have r : run (encode u) t (site u t j+↑(delay j))=carrier j := by
    rw [g.2 _ (by unfold site;omega)]
    unfold TrackBeacon.pair carrier site
    exact decide_eq_decide.mpr (by omega)
  have v := contact l f
  rw [r,show site u t j-↑(delay j)=tip u t-↑(depth (j+1)) by unfold site;omega,
      markedBit e] at v
  exact v

end Rule30.TrackRay
