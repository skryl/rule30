import Rule30.TrackSpoolSpindleThreadBoundary

/-!
A 34-cell resident X register turns every 96 ticks under the idle
edge of a Forward Hold. Eighteen ticks before a return, a generated
Forward arrival can choose whether to flip or hold the letter.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Thread (tone eff Before Register)
open Ruler (frame)
open HiddenTile (Strip tick)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 14000
set_option maxHeartbeats 9000000
set_option Elab.async false

def load (a : Bool) := if a then 0x304877a02 else 0x304877a9a
def page (a : Bool) := 0x3725ad000+letter a
def armed (a : Bool) := if a then 0x3048fc13f else 0x3048fc1fa
def layer (p s : Nat) : Nat → Nat
  | 0 => s
  | t+1 => HiddenTile.tick (2^34*tone (p+t)+layer p s t)%2^34
def fire (a b : Bool) (d : Nat) := 2^34*(2^4*d+Forward.state b)+armed a

theorem clock : ∀a : Bool,
    load a<2^34 ∧ page a<2^34 ∧ armed a<2^34 ∧ page a%256=letter a ∧
    layer 0 (load a) 6=page a ∧ layer 6 (page a) 96=page (!a) ∧
    layer 6 (page a) 78=armed a := by
  decide +kernel

theorem out : ∀a b : Bool,∀d : Fin 64,
    advance (fire a b d.val) 18%256=letter (a ^^ b) := by
  decide +kernel

theorem quiet : ∀a b : Bool,∀t : Fin 18,
    advance (2^34*Forward.state b+armed a) t.val%4=advance (armed a) t.val%4 := by
  decide +kernel

variable {x : Row} {j : Int} {a b : Bool}
theorem release (h : Strip x (j-34) 34 (armed a)) (r : Register x j b) :
    X (frame x 18) (j-34) (a ^^ b) := by
  have g : Strip x j 4 (Forward.state b) := fun i l => (r i l).symm
  obtain ⟨u,v⟩ := Burst.room g (by cases b <;> decide) 6
  have z := HiddenTile.Pace.join h v (clock a).2.2.1
  exact (steps z 18).trim (Nat.le_refl _) (out a b u)

theorem shield (h : Strip x (j-34) 34 (armed a)) (r : Register x j b)
    (i : Nat) (l : i<18) : Strip (frame x i) (j-34) 2 (advance (armed a) i%4) := by
  have g : Strip x j 4 (Forward.state b) := fun i l => (r i l).symm
  have z := HiddenTile.Pace.join h g (clock a).2.2.1
  exact (steps z i).trim (by change 2≤38-2*i;omega) (quiet a b ⟨i,l⟩)

end Rule30.TrackSpool.Spindle.Watch
