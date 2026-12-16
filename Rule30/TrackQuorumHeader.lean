import Rule30.TrackLyricPath
import Rule30.TrackNeedleLength
import Rule30.DoubleRelayBobbinUniversalBinaryExact
import Rule30.DoubleRelayBobbinTrackFixed

/-! A large common window on the ordinary eight-rule Queue. The
header calibration period has more factors of two than are needed
to reset the header itself. Three rays per two doublings give a
uniform western margin. Near the origin only the first rule is
visible for a long time, even on the universal compiler. -/
namespace Rule30.TrackQuorum.Header
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def width (P : Word) := Queue.width (Track.Shape.table P)
def five (P : Word) : Fin (Track.Shape.table P).size := ⟨5,by change 5<8;decide⟩
def zero (P : Word) : Fin (Track.Shape.table P).size := ⟨0,by change 0<8;decide⟩
def value : Nat := 0x4924924d2

theorem atZero (P : Word) :
    Queue.signals ((Track.Shape.table P).rules (zero P))=value := by
  change Queue.signals [false,false,true,false,false,false,false,false,false,false,false,false]=value
  decide +kernel

theorem atFive (P : Word) :
    (Track.Shape.table P).rules (five P)=Track.Shape.long P := by
  have h := congrArg (fun v : List Word => v[5]?) (Track.Shape.fixed P)
  dsimp only at h
  rw [Track.Shape.appendants,List.getElem?_eq_getElem (by rw [List.length_ofFn];change 5<8;decide),
    List.getElem_ofFn] at h
  exact Option.some.inj h

theorem lower (P : Word) : 35≤width P ∧ 24*P.length+11≤width P := by
  have a := Queue.enough (Track.Shape.table P) (zero P)
  rw [atZero] at a
  have b : 34≤value.log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have c := Queue.enough (Track.Shape.table P) (five P)
  rw [atFive] at c
  let w := Track.Shape.long P
  have d : 2^(24*P.length+10)≤Queue.signals w := by
    have e := TrackNeedle.weight w
    have g : 3*w.length=24*P.length+10+2 := by
      rw [show w=Track.Shape.long P by rfl,Track.Shape.long_length];omega
    rw [g,Nat.pow_add 2 _ 2] at e
    rw [Queue.signals]
    omega
  have e : 24*P.length+10≤(Queue.signals w).log2 :=
    (Nat.le_log2 (by have := Nat.two_pow_pos (24*P.length+10);omega)).mpr d
  change (Queue.signals w).log2<width P at c
  change value.log2<width P at a
  omega

theorem scale (P : Word) :
    (Queue.panel (Track.Shape.table P)).P=2^(8*width P+4) := by
  change HeadBoundary.power ((Queue.data (Track.Shape.table P)).length+2)*2^4=_
  rw [HeadBoundary.power,Queue.length,
    show Queue.width (Track.Shape.table P)*(Track.Shape.table P).size=8*width P
      by exact Nat.mul_comm (width P) 8,
    Nat.mul_comm 2 (2^_),←Nat.pow_succ,←Nat.pow_add]
  congr 1

theorem reset (P w : Word) (j : Int) (l : -4*(width P:Int)-1≤j) :
    (Queue.code (Track.Shape.table P)).row w j=
      frame (Queue.panel (Track.Shape.table P)).e.seed 1 j := by
  let p := Track.Shape.table P
  have b : Queue.stop p=(8:Int)*↑(width P)+1 := by
    rw [Queue.stop,Queue.length,show Queue.width p*p.size=8*width P
      by exact Nat.mul_comm (width P) 8]
    omega
  have a := TrackLyric.Epoch.period
    (TrackLyric.Three.blank (TrackLyric.Epoch.east p) (4*width P+1)) 1
      (2*Queue.launch 0 w) (z:=j) (by rw [b];omega)
  rw [Queue.encoded,Queue.prepared,Queue.stamp,scale,
    show 8*width P+4=2*(4*width P+1)+1+1 by omega,Nat.pow_succ,
    Nat.mul_assoc,Nat.add_comm _ 1]
  exact a

/-- A finite 36-cell reference row, with zeros elsewhere. -/
def reference : Row := fun i =>
  if i=0 then true else if 0<i then value.testBit (i-1).toNat else false

theorem front (P : Word) (i : Int) (h : i≤width P) :
    (Queue.panel (Track.Shape.table P)).e.seed i=reference i := by
  let p := Track.Shape.table P
  have a : width P≤(Queue.data p).length := by
    rw [Queue.length]
    exact Nat.le_mul_of_pos_right _ p.positive
  change HeadSplit.header (Queue.data p).length (Watched.pack (Queue.data p)) i=reference i
  rw [HeadSplit.header,reference]
  by_cases e : i=0
  · rw [if_pos (Or.inl e),if_pos e]
  rw [if_neg (by omega),if_neg e]
  by_cases b : 0<i
  · rw [if_pos (by omega),if_pos b,Watched.pack_bit]
    have z := Queue.cell p (zero P) (i-1).toNat (by change _<width P;omega)
    rw [show (zero P).val=0 by rfl,Nat.mul_zero,Nat.zero_add] at z
    exact z.trans (congrArg (fun v : Nat => v.testBit (i-1).toNat) (atZero P))
  rw [if_neg (by omega),if_neg b]

theorem common (P w : Word) (t : Nat) (i : Int)
    (l : -4*(width P:Int)-1≤i-t) (h : i+t+2≤width P) :
    run ((Queue.code (Track.Shape.table P)).row w) t i=run reference (t+1) (i+1) := by
  have z : run ((Queue.code (Track.Shape.table P)).row w) t i=run (frame reference 1) t i := by
    apply light_cone
    intro j lo hi
    rw [reset P w j (by omega),frame,frame]
    apply light_cone
    intro k _ g
    exact front P k (by omega)
  have y := congrFun (Ruler.add reference 1 t) (i-t)
  rw [frame,frame,show i-↑t+↑t=i by omega,show i-↑t+↑(1+t:Nat)=i+1 by omega,Nat.add_comm 1 t] at y
  exact z.trans y.symm

def span : Nat := 84442495429115915

theorem fixedSize : span≤width Track.Fixed.P := by
  have a := (lower Track.Fixed.P).2
  rw [Track.Fixed.P,Universal.binary_payload] at a
  exact a

theorem fixed (w : Word) (t : Nat) (i : Int)
    (l : -4*(span:Int)-1≤i-t) (h : i+t+2≤span) :
    run (Track.Fixed.encoding.row w) t i=run reference (t+1) (i+1) := by
  have a := fixedSize
  exact common Track.Fixed.P w t i (by omega) (by omega)

end Rule30.TrackQuorum.Header
