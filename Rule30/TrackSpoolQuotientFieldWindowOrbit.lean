import Rule30.TrackSpoolQuotientFieldWindow
import Rule30.TrackSpoolQuotientFieldRound

/-!
A window certificate applies to any two target values, even with an
arbitrary further western continuation. Only the time series strictly
east of the two target rays is used to justify the command.
-/
namespace Rule30.TrackSpool.Quotient.Field.Window
open LampStop.Octave (Op)
open Ruler (frame)

def epoch (p : Port) (m : Nat) := p.tick m (fun _ => 8)

def Matches (x : Row) (p : Port) (b : Bool) :=
  ∀t,t<1780 → ∀k : Nat,0<k → index p.d+k<(atTick b t).width →
    frame x t (p.ray+↑k)=(atTick b t).word.testBit (index p.d+k)

theorem match_board (q : Fin 8) (v : List Op) (i m : Nat) :
    let x := board q v
    let p := port x v.length i
    Matches (frame x (epoch p m)) p (bit q v) := by
  let x := board q v
  let n := v.length
  let p := port x n i
  let d := p.d
  let z := stage x n
  intro _ _ t l k a h
  have y := local_cell x n d (fun _ => 8+t) k
  have g := see (train q v (d/2388)) t (index d+k) (by omega) h
  rw [Int.natCast_add,←Int.add_assoc] at g
  have w : p.ray<p.ray+↑k := by omega
  have e := (rays q v).right i (wait d (fun _ => 8+t)) m (j:=p.ray+↑k) w
  change frame (frame x (epoch p m)) t (p.ray+↑k)=_
  rw [←Ruler.add,show epoch p m+t=age n+(wait d (fun _ => 8+t)+period n*2^i*m) by
    change age n+(period n*2^i*m+(1776*(d/2388)+8))+t=_
    dsimp only [wait]
    omega,Ruler.add]
  exact e.trans (y.trans g)

def pair (x : Row) (j : Int) : Pair := (x j,x (j-1))

theorem step (x : Row) (t : Nat) (j : Int) :
    pair (frame x (t+1)) j =
      change (frame x t (j+1)) (frame x t (j+2)) (pair (frame x t) j) := by
  rw [pair,HiddenTile.advance,HiddenTile.advance,show j-1+1=j by omega,
    show j-1+2=j+1 by omega]
  rfl

variable {p : Port} {b : Bool} {x y : Row}

def fromTick (s : Schedule) (p : Port) := start s (index p.d)
def toTick (s : Schedule) (p : Port) := stop s (index p.d)
def duration (s : Schedule) (p : Port) := toTick s p-fromTick s p

theorem along (h : Matches x p b) (s : Schedule)
    (e : ∀r>p.ray,y r=frame x (fromTick s p) r) :
    Along s 0 1780 (index p.d) (lane b)
      (fun t => pair (frame y (t-fromTick s p)) p.ray) := by
  intro d l a g
  rw [Nat.zero_add] at a ⊢
  have f : fromTick s p≤d := ((on (inside _) l).mp a).1
  have matchAt (r : Nat) (a : 0<r) (v : r≤2) :
      frame y (d-fromTick s p) (p.ray+↑r) =
        ((lane b).after d).word.testBit (index p.d+r) := by
    have eq := Ruler.same (a:=p.ray+1) (fun j k => e j (by omega))
      (d-fromTick s p) (p.ray+↑r) (by omega)
    rw [←Ruler.add,Nat.add_sub_of_le f] at eq
    exact eq.trans (h d l r a (by unfold atTick;omega))
  dsimp only
  rw [show d+1-fromTick s p=d-fromTick s p+1 by omega,step,known]
  have r := matchAt 1 (by decide) (by decide)
  have q := matchAt 2 (by decide) (by decide)
  rw [show ((1:Nat):Int)=1 by rfl] at r
  rw [show ((2:Nat):Int)=2 by rfl] at q
  rw [r,q]

theorem act (h : Matches x p b) (s : Schedule)
    (v : (build s 0 (lane b) 1780).valid=full)
    (e : ∀r>p.ray,y r=frame x (fromTick s p) r) :
    pair (frame y (duration s p)) p.ray =
      (build s 0 (lane b) 1780).apply (index p.d) (pair y p.ray) := by
  have w : (build s 0 (lane b) 1780).valid.testBit (index p.d)=true := by
    rw [v,Plan.Packed.ones_bit,decide_eq_true (inside _)]
  have g := interval (inside _) w (along h s e)
  change pair (frame y (duration s p)) p.ray =
    (build s 0 (lane b) 1780).apply (index p.d)
      (pair (frame y (fromTick s p-fromTick s p)) p.ray) at g
  rwa [Nat.sub_self,Ruler.origin] at g

end Rule30.TrackSpool.Quotient.Field.Window
