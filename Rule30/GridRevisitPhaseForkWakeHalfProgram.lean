import Rule30.GridRevisitPhaseForkWakeHalfPort
import Rule30.GridRevisitPhaseForkXorInput

/-!
An arbitrary sequence of XOR instructions generates the elapsed count
and the payload on the same orbit. A 3,530-cell receiver sees both at
its first departure. The western exterior is unconstrained.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Fetch (Idle Signal)

def source (n : Nat) : Int := -5511*↑n
def point (n : Nat) := source n-3530
def base (n : Nat) := 11826+4097*n
def epoch (n : Nat) := base n+2438
def count (k : Nat) (w f : Bits) (n : Nat) := 270*k+Xor.charge (w k) f n
def data (k : Nat) (w f : Bits) (n : Nat) := Xor.value (w k) f n
def load (y : Row) (q w f : Bits) (n : Nat) : Row := fun i =>
  if i<point n then y i
  else if i<source n-3261 then (layer (offset (epoch n))).testBit (i-point n).toNat
  else if i<source n then (slab false (24+85*n)).testBit (i-(source n-3261)).toNat
  else Xor.machine q w f i

variable {q : Bits} {k : Nat}

theorem west (y : Row) (q w f : Bits) (n : Nat) (i : Int) (l : i<point n) :
    load y q w f n i=y i := by rw [load,if_pos l]

theorem east (y : Row) (q w f : Bits) (n : Nat) (i : Int) (l : source n≤i) :
    load y q w f n i=Xor.machine q w f i := by
  rw [load,if_neg (by unfold point;omega),if_neg (by omega),if_neg (by omega)]

theorem placed (y : Row) (q w f : Bits) (n : Nat) :
    Placed (load y q w f n) (source n) (24+85*n) (base n) := by
  constructor
  · intro i l
    change i<3261 at l
    rw [show width false=3261 by rfl,load,if_neg (by unfold point;omega),
      if_neg (by omega),if_pos (by omega),
      show (source n-↑(3261:Nat)+↑i-(source n-3261)).toNat=i by omega]
  intro i l
  rw [load,if_neg (by unfold point;omega),if_pos (by omega),
    show (source n-3261-269+↑i-point n).toNat=i by unfold point;omega]
  rfl

theorem computed (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    Signal (Xor.machine q w f) (source n) (24+85*n)
      (base n+34*count k w f n) (data k w f n) := by
  induction n with
  | zero =>
    rw [count,base,Xor.charge,show 11826+4097*0+34*(270*k+0)=11826+9180*k by omega]
    exact Fork.active _ _ _ h
  | succ n ih =>
    have a : Xor.Cell (Xor.machine q w f) (source n) (24+85*n) (f n) := by
      rw [source,show -5511*↑n=(0:Int)-5511*↑n by omega]
      exact Xor.installed _ _ _ _
    have v := a.pass ih
    rw [show source n-5511=source (n+1) by unfold source;omega,
      show 24+85*n+85=24+85*(n+1) by omega,
      show base n+34*count k w f n+Xor.period (data k w f n)=
        base (n+1)+34*count k w f (n+1) by
        unfold base count data Xor.period;rw [Xor.charge];omega] at v
    exact v

theorem arrive (y : Row) (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    Signal (load y q w f n) (source n) (24+85*n)
      (base n+34*count k w f n) (data k w f n) := by
  have a := computed w f h n
  have e (t : Nat) (i : Int) (l : source n≤i) :
      frame (load y q w f n) t i=frame (Xor.machine q w f) t i :=
    Ruler.same (east y q w f n) t i l
  refine ⟨?_,?_,a.2.2⟩
  · intro r l
    obtain ⟨b,u,v⟩ := a.1 r l
    refine ⟨b,?_,v⟩
    intro i g
    rw [e _ _ (by omega)]
    exact u i g
  intro i l
  rw [e _ _ (by omega)]
  exact a.2.1 i l

theorem program (y : Row) (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    let x := load y q w f n
    let c := count k w f n
    let b := data k w f n
    Full (frame x (epoch n)) (point n) (time c) (parity c) b b ∧
    LampStop.Octave.Half.Band.Idle (fun i => clock (offset (epoch n)+i))
      x (point n) (epoch n+time c) := by
  have z := placed y q w f n
  have a := arrive y w f h n
  exact ⟨z.run a,z.before a⟩

theorem raw (y : Row) (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    let x := load y q w f n
    let c := count k w f n
    let t := epoch n+time c
    let b := data k w f n
    frame x t (point n+5)=parity c ∧ frame x t (point n+16)=(b && !parity c) := by
  have v := (program y w f h n).1.front.raw
  rw [←Ruler.add] at v
  exact v

theorem active (y : Row) (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    let x := load y q w f n
    let c := count k w f n
    let t := epoch n+34*c
    Armed (frame x t) (source n-3261) (parity c) (data k w f n) := by
  have v := (placed y q w f n).ready (arrive y w f h n)
  have a := (v.1.arm v.2.1).1
  rw [←Ruler.add] at a
  exact a

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
