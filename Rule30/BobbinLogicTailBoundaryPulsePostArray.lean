import Rule30.BobbinLogicTailBoundaryPulsePostSearch

/-! Positioning for finite and infinite input records. The ordinary
finite loader reads data independently in two disjoint intervals
per record. Its left and right exteriors have constant phases.
The infinite row agrees through the end of every common prefix. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Request

def offset (m : Nat) := (684:Int)-↑(span m)
def finite (f : Data) (m : Nat) := HiddenTile.Fir.view (Toggle.board (seed f m)) (offset m)
def rack (f : Data) : Row := fun i =>
  if i≤ -684 then stock (-684-i).toNat else
  let j := (i+683).toNat
  record (f (j/976)) empty (975-j%976)

variable {x s : Tape} {n m j i : Nat} {o : Op} {f : Data}

theorem aligned (m : Nat) : offset m%20=0 := by rw [offset,span,size];omega

theorem east (f : Data) (m : Nat) (r : Int) (h : 0<r) (l : -offset m<r) :
    finite f m r=Three.wind 4 r := by
  have e := aligned m
  rw [finite,HiddenTile.Fir.view,Toggle.board,if_pos (by omega),Three.wind,
    Three.wind,Three.phaseBit,Three.phaseBit,show (offset m+r-1).toNat%20=(r-1).toNat%20 by omega]

theorem remaining (o : Op) (s : Tape) (j : Nat) : record o s (976+j)=s j := by
  rw [record,load,Rec.concat,if_neg (by omega),show 976+j-166=Field.width trailer+j by rw [wide];omega]
  exact Field.late _ _ _

theorem localBits (o : Op) (s : Tape) (l : j<976) :
    record o s j=record o empty j := by
  rw [record,record,load,load,Rec.concat,Rec.concat]
  split
  · rfl
  exact Field.early _ _ _ _ (by rw [wide];omega)

theorem payload (f : Data) (m j : Nat) : area f m stock (976*m+j)=stock j := by
  induction m with
  | zero => rw [show 976*0+j=j by omega];rfl
  | succ m ih =>
    rw [area,show 976*(m+1)+j=976+(976*m+j) by omega,remaining,ih]

theorem value (f : Data) (l : j<976*m) :
    area f m stock (976*m-1-j)=record (f (j/976)) empty (975-j%976) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [area]
    by_cases b : j<976*m
    · rw [show 976*(m+1)-1-j=976+(976*m-1-j) by omega,remaining,ih b]
    rw [localBits _ _ (by omega),show j/976=m by omega,
      show 976*(m+1)-1-j=975-j%976 by omega]

theorem literal (f : Data) (m j : Nat) (l : j<976*m) :
    finite f m (↑j-683)=record (f (j/976)) empty (975-j%976) := by
  rw [finite,HiddenTile.Fir.view,Toggle.board,offset,span,if_neg (by omega),
    show (-(684-↑(Field.width (pad m)+976*m:Nat)+(↑j-683):Int)).toNat=
        Field.width (pad m)+(976*m-1-j) by omega,seed,Field.late,value f l]

theorem west (f : Data) (m j : Nat) : finite f m (-↑(684+j:Nat))=stock j := by
  rw [finite,HiddenTile.Fir.view,Toggle.board,offset,span,if_neg (by omega),
    show (-(684-↑(Field.width (pad m)+976*m:Nat)+ -↑(684+j:Nat):Int)).toNat=
        Field.width (pad m)+(976*m+j) by omega,seed,Field.late,payload]

theorem common (f : Data) (m : Nat) (r : Int) (l : r<976*(m:Int)-683) :
    finite f m r=rack f r := by
  rw [rack]
  split
  · have h := west f m (-684-r).toNat
    rw [show -↑(684+(-684-r).toNat:Nat)=r by omega] at h
    exact h
  have h := literal f m (r+683).toNat (by omega)
  rw [show (↑(r+683).toNat:Int)-683=r by omega] at h
  exact h

theorem expose {a : Trace} (q : Shows (Toggle.board (seed f m)) (span m) a) :
    Shows (finite f m) 684 a := by
  intro t l
  rw [←q t l,trit,trit,Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,
    finite,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,offset,
    show (684:Int)-↑(span m)+(2-↑(684:Nat)+↑t)=2-↑(span m)+↑t by omega,
    show (684:Int)-↑(span m)+(1-↑(684:Nat)+↑t)=1-↑(span m)+↑t by omega]

end Request
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
