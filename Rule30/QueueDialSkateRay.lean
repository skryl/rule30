import Rule30.QueueDialSkateSpeed

/-! At each relative tick, read two adjacent cells and move west one step. The first deviation occurs at the exact offset of the initial rightmost defect. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def phase (t : Nat) (k : Nat) : Bool := Flare.bit (77+38*↑t-↑k)
def probe (x : Row) (m : Nat) :=
  run x (m/2) (-1-↑(m/2:Nat)-↑(m%2:Nat)) != phase (m/2) (m%2)

def sampleAt (x : Row) (limit i : Nat) :=
  i≤limit ∧ (∀k<i,probe x k=false) ∧ (i<limit → probe x i=true)

theorem clock (t k : Nat) : phase (t+143) k=phase t k := by
  apply Flare.same;omega

theorem ray (x : Row) (t : Nat) :
    probe x (2*t)=(run x t (-1-↑t) != phase t 0) ∧
    probe x (2*t+1)=(run x t (-2-↑t) != phase t 1) := by
  simp only [probe,show 2*t/2=t by omega,show (2*t+1)/2=t by omega,
    show 2*t%2=0 by omega,show (2*t+1)%2=1 by omega,Int.natCast_zero,Int.natCast_one,
    Int.sub_zero,show -1-↑t-1= -2-(t:Int) by omega]
  simp

theorem after (t : Nat) (i : Int) : frame rail t i=Flare.bit (78+i+40*↑t) := by
  induction t generalizing i with
  | zero => simp [Ruler.origin,rail]
  | succ t ih =>
    rw [Pulse.update,ih,ih,ih,
      show 78+i+40*↑t=78+(i+1)+40*↑t-1 by omega,
      show 78+(i+2)+40*↑t=78+(i+1)+40*↑t+1 by omega]
    change localRule _ _ _=_
    rw [Flare.tick];congr 1;omega

theorem compare (x : Row) (m : Nat) :
    probe x m=(frame x (m/2) (-1-↑m) != frame rail (m/2) (-1-↑m)) := by
  rw [probe,phase,after,
    show 78+(-1-↑m)+40*↑(m/2:Nat)=77+38*↑(m/2:Nat)-↑(m%2:Nat) by omega,frame,
    show -1-↑m+↑(m/2:Nat)= -1-↑(m/2:Nat)-↑(m%2:Nat) by omega]

def distance (p : Int) := (-1-p).toNat

theorem encounter (x : Row) (p : Int) (h : seek (-1) x rail p) :
    probe x (distance p)=true ∧ ∀m<distance p,probe x m=false := by
  let y := fun j => if j<0 then x j else rail j
  have a : p≤ -1 := h.1
  have g : Rightmost y rail p := by
    constructor
    · rw [show y p=x p by unfold y;rw [if_pos (by omega)]];exact h.2.1
    intro j l
    dsimp only [y]
    split
    · exact h.2.2 _ l (by omega)
    rfl
  have f (m : Nat) : frame x (m/2) (-1-↑m)=frame y (m/2) (-1-↑m) := by
    apply Pulse.cone
    intro i l r;unfold y;rw [if_pos (by omega)]
  constructor
  · rw [compare,f,show -1-↑(distance p)=p by unfold distance;omega]
    exact bne_iff_ne.mpr (Ruler.front g _).1
  intro m l
  rw [compare,f,(Ruler.front g _).2 _ (by unfold distance at l;omega)];simp

theorem score (x : Row) (p : Int) (h : seek (-1) x rail p) (limit i : Nat) :
    sampleAt x limit i ↔ i=min limit (distance p) := by
  have g := encounter x p h
  constructor
  · rintro ⟨l,a,b⟩
    have e : i≤distance p := by
      apply Nat.le_of_not_gt;intro f
      have y := a _ f;rw [g.1] at y;contradiction
    by_cases f : i<limit
    · have : ¬i<distance p := by
        intro d
        have y := b f;rw [g.2 _ d] at y;contradiction
      omega
    omega
  rintro rfl
  exact ⟨by omega,fun k l => g.2 _ (by omega),fun l => by rw [show min limit (distance p)=distance p by omega];exact g.1⟩

theorem world (x : Row) (s m : Nat) :
    probe (frame x s) m=
      (run x (s+m/2) (↑s-1-↑(m/2:Nat)-↑(m%2:Nat)) != phase (m/2) (m%2)) := by
  rw [compare,←Ruler.add,after,frame,phase,
    show 78+(-1-↑m)+40*↑(m/2:Nat)=77+38*↑(m/2:Nat)-↑(m%2:Nat) by omega,
    show -1-↑m+↑(s+m/2:Nat)=↑s-1-↑(m/2:Nat)-↑(m%2:Nat) by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
