import Rule30.QueueDialSkateRange

/-! A westbound diagonal can start on any even displacement from the
usual seam. The two bits of the comparator need only the phase modulo
143. No observation to the east of the starting pair is required. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
open Ruler (frame)
open Gauge (rail)
open Cursor (seek)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 400000

/-- Offset m is the right or left cell of pair m/2. The reader starts
2z moving cells west of Skate's original start. -/
def expected (z m : Nat) :=
  Flare.bit (77-2*↑z+38*↑(m/2:Nat)-↑(m%2:Nat))

def probe (z : Nat) (x : Row) (m : Nat) :=
  frame x (m/2) (-1-2*↑z-↑m) != expected z m

def hit (z : Nat) (x : Row) (limit i : Nat) :=
  i≤limit ∧ (∀k<i,probe z x k=false) ∧ (i<limit → probe z x i=true)

theorem periodic (z m : Nat) :
    expected (z+143) m=expected z m ∧ expected z (m+286)=expected z m := by
  unfold expected
  constructor <;> apply Flare.same <;> omega

theorem world (z : Nat) (x : Row) (t m : Nat) :
    probe z (frame x t) m =
      (run x (t+m/2) (↑t-1-2*↑z-↑(m/2:Nat)-↑(m%2:Nat)) != expected z m) := by
  rw [probe,←Ruler.add,frame,
    show -1-2*↑z-↑m+↑(t+m/2:Nat)=↑t-1-2*↑z-↑(m/2:Nat)-↑(m%2:Nat) by omega]

theorem compare (z : Nat) (x : Row) (m : Nat) :
    probe z x m=(frame x (m/2) (-1-2*↑z-↑m) != frame rail (m/2) (-1-2*↑z-↑m)) := by
  rw [probe,expected,Skate.after]
  congr 2
  omega

theorem encounter {x : Row} {p : Int} (h : seek (-1) x rail p)
    {z : Nat} (l : 2*z≤Skate.distance p) :
    probe z x (Skate.distance p-2*z)=true ∧ ∀m<Skate.distance p-2*z,probe z x m=false := by
  let y := fun j => if j<0 then x j else rail j
  have a : p≤ -1 := h.1
  have g : Rightmost y rail p := by
    constructor
    · rw [show y p=x p by unfold y;rw [if_pos (by omega)]];exact h.2.1
    intro j e
    dsimp only [y]
    split
    · exact h.2.2 _ e (by omega)
    rfl
  have f (m : Nat) :
      frame x (m/2) (-1-2*↑z-↑m)=frame y (m/2) (-1-2*↑z-↑m) := by
    apply Pulse.cone
    intro i u r;unfold y;rw [if_pos (by omega)]
  unfold Skate.distance at l
  constructor
  · rw [compare,f,show -1-2*↑z-↑(Skate.distance p-2*z:Nat)=p by unfold Skate.distance;omega]
    exact bne_iff_ne.mpr (Ruler.front g _).1
  intro m e
  rw [compare,f,(Ruler.front g _).2 _ (by unfold Skate.distance at e;omega)];simp

theorem reached {x : Row} {p : Int} (h : seek (-1) x rail p)
    {z : Nat} (l : 2*z≤Skate.distance p) (limit i : Nat) :
    hit z x limit i ↔ i=min limit (Skate.distance p-2*z) := by
  obtain ⟨u,v⟩ := encounter h l
  constructor
  · rintro ⟨g,a,b⟩
    have e : i≤Skate.distance p-2*z := by
      apply Nat.le_of_not_gt;intro f
      have y := a _ f;rw [u] at y;contradiction
    by_cases f : i<limit
    · have : ¬i<Skate.distance p-2*z := by
        intro d
        have y := b f;rw [v _ d] at y;contradiction
      omega
    omega
  rintro rfl
  exact ⟨by omega,fun k e => v _ (by omega),fun e => by
    rw [show min limit (Skate.distance p-2*z)=Skate.distance p-2*z by omega];exact u⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
