import Rule30.TrackSpoolSpindleAxleLoop

/-!
A common background for every input and width. The emitted trit is
at moving coordinate zero. Pulling back its period-20 padding can
change at most 22 more western cells per tick because each phase
has a 010 synchronizing word. The keep passes align period 12.
-/
namespace Rule30.TrackSpool.Spindle.Axle
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile (Strip)
open Watch.Four.Rail (Lock Same identical)
open Quotient.Delay.Select (advance steps)
open Ruler (frame background)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

def three := 0xfc710fc710fc710
def pin (t : Nat) := ([3,9,4,0,1,6,13,8,0,10,0,16] : List Nat)[t]?.getD 0

theorem lockTable : ∀t : Fin 12,
    let y := advance three t.val
    let r := pin t.val
    r<18 ∧ y.testBit r=false ∧ y.testBit (r+1)=true ∧ y.testBit (r+2)=false := by
  decide +kernel

theorem tile (k : Int) : Strip background (20*k) 60 three := by
  intro i l
  rw [Ruler.background,show (20*k+↑i)%20=↑i%20 by omega]
  exact (by decide : ∀r : Fin 60,(Weighted.code Weighted.pad).testBit ((↑r.val:Int)%20).toNat=
    three.testBit r.val) ⟨i,l⟩

theorem lock (b : Int) (n : Nat) :
    ∃p,b-22≤p ∧ p+2<b ∧ Lock (frame background n) p := by
  let t := n%12
  let r := pin t
  let k := (b-3-↑r)/20
  have f := lockTable ⟨t,by unfold t;omega⟩
  have a : r<18 := f.1
  have g : Strip (frame background n) (20*k) 20 (advance three t) := by
    rw [show n=12*(n/12)+t by unfold t;omega,Ruler.add,Ruler.steady]
    intro i l
    exact steps (tile k) t i (by unfold t;omega)
  refine ⟨20*k+↑r,by unfold k;omega,by unfold k;omega,?_⟩
  rw [Lock,g _ (by omega),show 20*k+↑r+1=20*k+↑(r+1) by omega,
    show 20*k+↑r+2=20*k+↑(r+2) by omega,g _ (by omega),g _ (by omega)]
  exact f.2

variable {x : Row} {j : Int} {L r q t : Nat} {P w : Word} {b : Bool}

theorem restore (h : Same (frame x t) (frame background t) j) :
    Same x background (j-↑(22*t:Nat)) := by
  induction t generalizing j with
  | zero =>
    rw [Ruler.origin,Ruler.origin] at h
    rw [Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
    exact h
  | succ t ih =>
    obtain ⟨p,r,l,a⟩ := lock j (t+1)
    rw [Ruler.add,Ruler.add background] at h
    rw [Ruler.add] at a
    intro i f
    exact ih (identical h a l) i (by omega)

theorem left (h : Launch x j L b) : Same (view x j) background 0 := by
  intro i l
  let k := (-1-i).toNat/20
  let z := (i%20).toNat
  have g := h.near.tape k z (by unfold z;omega)
  rw [show (0:Int)-20*(↑k+1)+↑z=i by unfold z k;omega] at g
  exact g.symm

def canonical (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) :=
  view (board P r D a w) (edge P r D.width)

theorem exterior {D : Reel.Plan} (a : Nat) (l : 2^r∣a)
    (o : Burst.odd a r=true) (g : P[q]?=some true) :
    let m := D.width
    let y := canonical P r D a w
    Same y background (-↑(22*date P r m:Nat)) ∧
      Pulse.Blank y ↑(width (edge P r m) (bound P w r m)) := by
  dsimp only
  constructor
  · rw [←Int.zero_sub]
    apply restore
    rw [canonical,focus,show frame background (date P r D.width)=background by
      rw [←alignment P r D.width,Ruler.steady]]
    exact left (connection (D:=D) (w:=w) a l o g).2.1
  intro i h
  exact east P r D a w _ (by unfold width at h;omega)

end Rule30.TrackSpool.Spindle.Axle
