import Rule30.DrumPitchLogicIntakeBeaconTrigger

/-! A stationary first report, including the time before the
carrier starts. A putative earlier marker propagates far enough
to contradict the short-marker theorem after the start. Writing
the one payload cell leaves the entire header and supply intact. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
open DrumMirror.Rail (shift shifted code)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def pattern (n : Nat) : Row := fun i =>
  if i<0 then code (stock n) i else (word 3).testBit i.toNat

/-- The test is simply equality to a single fixed contiguous word.
The payload cell at offset 19 does not participate. -/
theorem matching (x : Row) (s : Int) (n t : Nat) :
    Fires x s n t ↔ ∀i : Int,-57*(n:Int)≤i → i<19 → run x t (s+i)=pattern n i := by
  constructor
  · intro h i lo hi
    rw [pattern]
    split
    next e =>
      have z := h.1 i (by rw [length];omega) e
      rwa [shift,show i- -s=s+i by omega] at z
    have z := (h.2 i.toNat (by omega)).symm
    rwa [shift,show 0+↑i.toNat- -s=s+i by omega] at z
  intro h
  constructor
  · intro i lo hi
    rw [length] at lo
    have z := h i (by omega) (by omega)
    rw [shift,show i- -s=s+i by omega,z,pattern,if_pos hi]
  intro i hi
  have z := h (i:Int) (by omega) (by omega)
  rw [shift,show 0+↑i- -s=s+i by omega,z]
  rw [pattern,if_neg (by omega),show (i:Int).toNat=i by omega]

def Station (x : Row) (s : Int) (b : Bool) := Ready (shift x (-s)) false b

variable {x : Row} {s : Int} {b : Bool} {l : Nat}

theorem Station.advance (h : Station x s b) (k : Nat) :
    Station (run x (78*k)) (s-36*(k:Int)) b := by
  have u : stepBy (shift x (-s)) (2*k)=shift (run x (78*k)) (-(s-36*(k:Int))) := by
    funext i
    rw [place,shift,shifted,shift]
    exact East.sameSite (by omega) (by omega)
  have a := Ready.even h k
  rw [u] at a
  exact a

theorem Station.report (h : Station x s b) (n : Nat) : Mark (shift x (-s)) n ∧ x (s+19)=b := by
  have z := (h n).payload
  rw [shift,show 19- -s=s+19 by omega] at z
  exact ⟨(h n).mark,z⟩

theorem Station.write (h : Station x s b) (v : Bool) :
    Station (EdgeTrain.put x (s+19) v) s v := by
  intro n
  have m := (h n).mark
  have p : Mark (shift (EdgeTrain.put x (s+19) v) (-s)) n := by
    constructor
    · intro i lo hi
      rw [shift,EdgeTrain.put,if_neg (by omega)]
      exact m.1 _ lo hi
    intro i hi
    rw [shift,EdgeTrain.put,if_neg (by omega)]
    exact m.2 _ hi
  have z := p.flow
  rw [shift,EdgeTrain.put,if_pos (by omega)] at z
  exact z

/-- One fixed marker for every distance. Its width depends only
on the launch time, including for an arbitrary pre-launch history. -/
theorem firstReport (h : Station (run x (78*l)) s b) (k : Nat) :
    First x (s-36*(k:Int)) (2*l+1) (78*l+78*k) b := by
  have a := (h.advance k).report (2*l+1)
  rw [←run_add] at a
  refine ⟨a.1,a.2,?_⟩
  intro t ht p
  have m := (Flow.even l p.flow).mark
  have z : stepBy (shift (run x t) (-(s-36*(k:Int)))) (2*l)=
      shift (run (shift (run x (78*l)) (-s)) t) (18*↑(2*l+2*k:Nat)) := by
    funext i
    rw [place,shift,shifted,shift,shifted,←run_add,←run_add]
    exact East.sameSite (by omega) (by omega)
  rw [z] at m
  exact absent h (2*l+2*k) t (by omega) m

theorem periodic (h : Station (run x (78*l)) s b) :
    Rotor.Front.Pulse.eventuallyRepeats x := by
  apply Rotor.Front.Pulse.half_period (78*l+39) (78*l) 57 (s-78*l-57) (by decide)
  intro i lo
  let j := i+78*l+57-s
  have z := (Ready.west h j (by unfold j;omega)).symm
  rw [place,shift,shifted,shift,←run_add] at z
  rw [Ruler.frame,Ruler.frame]
  exact (East.sameSite (by omega) (by unfold j;omega)).trans
    (z.trans (East.sameSite (by omega) (by unfold j;omega)))

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
