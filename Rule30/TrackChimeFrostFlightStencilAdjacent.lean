import Rule30.TrackChimeFrostFlightStencilRace

/-! When the first high is two cells east, it necessarily
reaches the immediate neighbor on the following tick. The
gap length gives the exact time of this single-site event. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {x : Row} {a : Int} {n m : Nat}

theorem oneHigh (e : leads x a n m) :
    ray x a (n+(m+1)/2) 0=true ∧
      ∀t,t<(m+1)/2 → ray x a (n+t) 0=false := by
  constructor
  · by_cases z : m%2=0
    · rw [front e _ _ (by omega)]
      exact decide_eq_true (by omega)
    rw [show n+(m+1)/2=n+m/2+1 by omega,rise,
      front e _ _ (by omega),front e _ _ (by omega),
      decide_eq_false (by omega : 0+2*(m/2)≠m),
      decide_eq_true (by omega : 0+1+2*(m/2)=m),
      Bool.true_or,Bool.false_xor]
  intro t h
  rw [front e _ _ (by omega)]
  exact decide_eq_false (by omega)

def lead (i : Nat) := (gap i+1)/2

def east (x : Row) (i t : Nat) := run x t (receiver i t+1)

theorem normalized (x : Row) (i t : Nat) :
    east x i t=ray x (offset i) t 0 := by
  unfold east receiver ray Ruler.frame
  congr 1;omega

theorem range (i : Nat) :
    2*lead i+2≤singleton.distance (3*i+1) ∧ lead i≤crossing i := by
  have h := (nearest i).2
  have p : offset i=15-↑(singleton.distance (3*i+1)) := rfl
  unfold lead crossing;omega

theorem limits (i : Nat) :
    phase (trace i) (unitAt i)≤lead i ∧ lead i≤phase (trace i) (unitAt i)+1 ∧
      lead i<2*unitAt i := by
  have a := (range i).2
  have z := prompt i
  rw [earliest,lead]
  unfold lead at a
  omega

theorem firstEast (w : Word) (i : Nat) (l : age w≤unitAt i) :
    let t := unitAt i-age w
    east (seed w) i (t+lead i)=true ∧
      ∀s,s<lead i → east (seed w) i (t+s)=false := by
  have e (s : Nat) : east (seed w) i (unitAt i-age w+s)=
      ray spark (offset i) (unitAt i+s) 0 := by
    rw [normalized,seed,ray,ray,←Ruler.add,
      show age w+(unitAt i-age w+s)=unitAt i+s by omega]
  have b := oneHigh (nearest i).1
  dsimp only
  rw [e]
  exact ⟨b.1,fun t g => by rw [e];exact b.2 t g⟩

theorem strongLead (i : Nat) :
    ray spark (offset i) (unitAt i+lead i) 0=true :=
  (oneHigh (nearest i).1).1

end Rule30.TrackChime.Frost.Flight.Stencil
