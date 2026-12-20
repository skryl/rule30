import Rule30.BobbinLogicTailBoundaryPulsePostPin

/-! The clock switch is followed by 4+7m gain words and a common reset.
The marked case produces precisely 56(m+1) pulses and a fence at
the fixed countdown cut. The passive case has no fence at any time. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post.Pin
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option Elab.async false

def pad (m : Nat) := List.replicate ((9+4*m)%10) false
def blocks (m : Nat) := 4+7*m
def west (m : Nat) := Charge.gains (blocks m) (prefixTape Reset.route stock)
def seed (m : Nat) (b : Bool) := prefixTape (pad m) (gate b (west m))
def span (m : Nat) := Field.width (pad m)+88+152*blocks m+354
def shift (m : Nat) := (36:Int)-↑(span m)
def row (m : Nat) (b : Bool) :=
  HiddenTile.Fir.view (Toggle.board (seed m b)) (shift m)
def pin (m : Nat) : Int := 1006+1064*↑m

theorem aligned (m : Nat) : shift m%20=0 := by
  have e (k : Nat) : Field.width (List.replicate k false)=14*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,Field.width,ih,show extent false=14 by rfl]
      omega
  unfold shift span pad blocks
  rw [e];omega

theorem right (m : Nat) (b : Bool) (i : Int) (l : -shift m<i) :
    row m b i=Three.wind 4 i := by
  have a := aligned m
  have d : shift m≤0 := by unfold shift span;omega
  rw [row,HiddenTile.Fir.view,Toggle.board,if_pos (by omega),Three.wind,
    Three.wind,Three.phaseBit,Three.phaseBit,
    show (shift m+i-1).toNat%20=(i-1).toNat%20 by omega]

theorem serves (m : Nat) (b : Bool) : drop (seed m b) (span m)=stock := by
  have bank (k : Nat) (s : Tape) : drop (Charge.gains k s) (152*k)=s := by
    induction k with
    | zero => funext i;rw [drop,Nat.mul_zero,Nat.zero_add];rfl
    | succ k ih =>
      rw [Charge.gains,show 152*(k+1)=Field.width Wake.gain+152*k by
        rw [show Field.width Wake.gain=152 from rfl];omega,
        Rec.split,show drop (prefixTape Wake.gain _) _=_ from
          (funext (Field.late Wake.gain _))]
      exact ih
  rw [span,seed,Rec.split,Rec.split _ (_+88),Rec.split _ (Field.width (pad m)),
    show drop (prefixTape (pad m) _) _=_ from (funext (Field.late (pad m) _)),
    gate,Rec.tail,west,bank]
  exact funext (Field.late Reset.route _)

theorem left (m : Nat) (b : Bool) (i : Nat) :
    row m b (-↑(36+i:Nat))=stock i := by
  rw [row,HiddenTile.Fir.view,Toggle.board,shift,if_neg (by omega),
    show (-(36-↑(span m)+ -↑(36+i:Nat):Int)).toNat=span m+i by omega]
  exact congrFun (serves m b) i

private theorem path {x s : Tape} {n k j : Nat} (p : List Bool) (q : Distance x n (5+j))
    (hn : 2≤n) (d : drop x n=prefixTape p (gate true (Charge.gains k (prefixTape Reset.route s)))) :
    Future x (n+(Field.width p+88+152*k+354)) ((stack (4+8*k+20)).reverse++fence) := by
  have h := contact hn p q d
  rw [show n+(Field.width p+88+152*k+354)=n+Field.width p+88+152*k+354 by omega]
  exact (Pin.charge (k:=k) (s:=s) (by omega) h.1 h.2).1

private theorem emitted (p : List Bool) (k : Nat) (s : Tape) :
    let y := prefixTape p (gate true (Charge.gains k (prefixTape Reset.route s)))
    Shows (Toggle.board y) (Field.width p+88+152*k+354) ((stack (4+8*k+20)).reverse++fence) := by
  let y := prefixTape p (gate true (Charge.gains k (prefixTape Reset.route s)))
  let i := 4+8*k+23
  obtain ⟨a,d⟩ := Field.Machine.Fixed.start i false y
  have f := a.pulses
  rw [show 3*i=5+(3*i-5) by unfold i;omega] at f
  have h := path (k:=k) (s:=s) p f (by omega) d
  have e := installed y
  refine Toggle.expose (r:=Field.width p+88+152*k+354) e.1 a.pulses
    (d.trans e.2.symm) h (by omega) ?_
  rw [List.length_append,List.length_reverse,stack,train_size,show fence.length=26 by rfl]
  unfold i;omega

theorem fired (m : Nat) :
    Shows (Toggle.board (seed m true)) (span m) ((stack (56*(m+1))).reverse++fence) := by
  rw [show 56*(m+1)=4+8*blocks m+20 by unfold blocks;omega]
  exact emitted (pad m) (blocks m) stock

theorem launch (m : Nat) : Echo.At (row m true) 36 (14*(m+1)) := by
  refine ⟨by decide,?_,funext (left m true)⟩
  rw [Reset.Stored,show 4*(14*(m+1))=56*(m+1) by omega]
  intro t l
  rw [←fired m t l,trit,trit,Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,
    row,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,shift,
    show (36:Int)-↑(span m)+(2-↑(36:Nat)+↑t)=2-↑(span m)+↑t by omega,
    show (36:Int)-↑(span m)+(1-↑(36:Nat)+↑t)=1-↑(span m)+↑t by omega]

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post.Pin
