import Rule30.TrackQuorumHeader
import Rule30.TrackQuorumFixed

/-! How far behind the rightmost characteristic must a sound
physical signal travel? All queues with a common prefix agree on
the whole eastern region for all time. This is independent of
the amount of processing applied to the observations. -/
namespace Rule30.TrackQuorum
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Header (span width)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def margin (P z : Word) := 4*width P+4+3*(3*z.length/2)

theorem offset (P z u : Word) :
    ∃m : Nat,Queue.stamp (Track.Shape.table P) (z++u)=
      Queue.stamp (Track.Shape.table P) z+2^(2*(4*width P+2+3*z.length/2)+1)*m := by
  let d := 2*(4*width P+2+3*z.length/2)+1
  let e := (8*width P+4)+(3*z.length+1)
  have h : d≤e := by unfold d e;omega
  refine ⟨2^(e-d)*(Queue.body u/2),?_⟩
  rw [Queue.stamp,Queue.stamp,Header.scale,age z (show Queue.body u=2^1*(Queue.body u/2)
      from (Queue.twice u).symm),Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add]
  rw [←Nat.mul_assoc (2^d),←Nat.pow_add,Nat.add_sub_of_le h]
  unfold e
  omega

theorem prefixRow (P z u : Word) (j : Int) (l : -↑(margin P z)≤j) :
    (Queue.code (Track.Shape.table P)).row (z++u) j=
      (Queue.code (Track.Shape.table P)).row z j := by
  let p := Track.Shape.table P
  have b : Queue.stop p=(8:Int)*↑(width P)+1 := by
    rw [Queue.stop,Queue.length,show Queue.width p*p.size=8*width P
      by exact Nat.mul_comm (width P) 8]
    omega
  obtain ⟨m,e⟩ := offset P z u
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared,e]
  exact TrackLyric.Epoch.period
    (TrackLyric.Three.blank (TrackLyric.Epoch.east p) (4*width P+2+3*z.length/2)) _ m
      (z:=j) (by rw [b];unfold margin at l;omega)

theorem prefixRun (P z u v : Word) (t : Nat) (i : Int) (l : t-i≤margin P z) :
    run ((Queue.code (Track.Shape.table P)).row (z++u)) t i=
      run ((Queue.code (Track.Shape.table P)).row (z++v)) t i := by
  apply light_cone
  intro j h _
  rw [prefixRow P z u j (by omega),prefixRow P z v j (by omega)]

def lag : Nat := 337769981716463664

theorem early (u v : Word) (t : Nat) (i : Int) (l : t-i≤lag) :
    run (Track.Fixed.encoding.row u) t i=run (Track.Fixed.encoding.row v) t i := by
  have q := Header.fixedSize
  exact prefixRun Track.Fixed.P [] u v t i
    (by unfold margin;unfold lag at l;unfold Header.span at q;omega)

/-- A monitor may inspect any predetermined collection of sites
and dates. All of its decisions within this region are shared by
every universal input, including true infinite loops. -/
theorem sameSamples {I : Type} (site : I → Int) (time : I → Nat)
    (l : ∀i,time i-site i≤lag) (w : Word) (n : Nat) :
    (fun i => run (Track.Fixed.encoding.row w) (time i) (site i))=
      (fun i => run (infinite n) (time i) (site i)) := by
  funext i
  exact early w (Track.Fixed.input loop ⟨0,n,0⟩) _ _ (l i)

theorem necessary {I : Type} (site : I → Int) (time : I → Nat)
    (F : (I → Bool) → Prop) (w : Word)
    (hit : F (fun i => run (Track.Fixed.encoding.row w) (time i) (site i)))
    (safe : ∀n,F (fun i => run (infinite n) (time i) (site i)) → Track.Fixed.report (infinite n)) :
    ∃i : I,lag<time i-site i := by
  apply Classical.byContradiction
  intro e
  have u (i : I) : time i-site i≤lag := by
    exact Int.le_of_not_gt (fun r => e ⟨i,r⟩)
  rw [sameSamples site time u w 0] at hit
  exact never 0 (safe 0 hit)

end Rule30.TrackQuorum
