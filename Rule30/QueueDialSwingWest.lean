import Rule30.QueueDialSwingCross

/-! Among four observed differences, the westernmost one is exactly the next rear. Absolute ages appear only in the proof. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (agrees seek first beats)
local notation "unitClock" => Portico.unit
def west (cap : Int) (base x y v w : Row) (i : Int) :=
  ∃a b c d,seek cap x base a ∧ seek cap y base b ∧ seek cap v base c ∧ seek cap w base d ∧
    i=min a (min b (min c d))

def bearing (cap : Int) (x base : Row) (u v w s : Nat) (i : Int) :=
  west cap base (frame x u) (frame x (u+v)) (frame x (u+v+w)) (frame x (u+v+w+s)) i

variable (q : Clock) (d : Nat)

def place (k : Nat) : Int :=
  if k=4 then q.tap (d+3) else if k%2=0 then q.tap (d+2) else q.tap (d+1)

theorem support (k r m : Nat) (e : P d*k=2^r*(2*m+1)) (i : Int) :
    seek q.d (q.row (P d*k)) q.x i ↔ i=q.tap r := by
  rw [e,←Nat.zero_add (2^r*_),←q.zero]
  exact Cursor.found q _ (Cursor.detect q ..) _

theorem site (k : Nat) (l : 1≤k) (r : k≤6) (i : Int) :
    seek q.d (q.row (P d*k)) q.x i ↔ i=place q d k := by
  have s : 2^(d+2)=P d*2 := Nat.pow_succ _ (d+1)
  have v : 2^(d+3)=P d*4 := by rw [Nat.pow_succ _ (d+2),s];omega
  rcases show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact support q d _ (d+1) 0 rfl _
  · exact support q d _ (d+2) 0 (by rw [s];omega) _
  · exact support q d _ (d+1) 1 rfl _
  · exact support q d _ (d+3) 0 (by rw [v];omega) _
  · exact support q d _ (d+1) 2 rfl _
  · exact support q d _ (d+2) 1 (by rw [s];omega) _

theorem cycle (k : Nat) (l : 1≤k) (r : k≤3) (i : Int) :
    west q.d q.x (q.row (P d*k)) (q.row (P d*(k+1))) (q.row (P d*(k+2))) (q.row (P d*(k+3))) i
      ↔ i=q.tap (d+3) := by
  have g : q.tap (d+2)<q.tap (d+1) := q.decrease (d+1)
  have f : q.tap (d+3)<q.tap (d+2) := q.decrease (d+2)
  have a := site q d k l (by omega)
  have b := site q d (k+1) (by omega) (by omega)
  have c := site q d (k+2) (by omega) (by omega)
  have y := site q d (k+3) (by omega) (by omega)
  simp only [west,a,b,c,y]
  rcases show k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl
  all_goals
    simp [place]
    omega

theorem point (z : q.P=1) (a : Nat) (h : a≤2*P d) (u : Nat) (i : Int)
    (l : 0<u ∧ u≤P d ∧ P d∣a+u) :
    bearing q.d (q.row a) q.x u (P d) (P d) (P d) i ↔ i=q.tap (d+3) := by
  obtain ⟨k,g,r,e⟩ := range d a h u l
  rw [bearing,Gong.relative q z,Gong.relative q z,Gong.relative q z,Gong.relative q z,
    ←Nat.add_assoc a u,←Nat.add_assoc a (u+P d),←Nat.add_assoc a (u+P d+P d),
    ←Nat.add_assoc a u,←Nat.add_assoc a (u+P d),←Nat.add_assoc a u,e]
  have y := cycle q d k g r i
  simp only [Nat.mul_succ] at y
  exact y

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
