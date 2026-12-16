import Rule30.QueueVetoFuseTrackBoundarySpeed

/-! Echoes and late readings inside the entire guaranteed
two-tick opportunity interval of TrackWest. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Boundary
open Queue.Flare (bit)

def ceilingAt (c : Clock) (start : Int) :=
  max (bound c start) (4*(c.d-start)+28)

variable {c : Clock} {a p : Int} {n j δ : Nat}

theorem shifted (h : Base c.x a p) (l : 2^(j+1)∣c.E+n)
    (b : Blank (frame (c.row n) δ) (c.tap (j+1))) (r : 2*δ≤j) :
    ↑j≤ceilingAt c a := by
  have z := returnAt c n j l
  have v := ceiling c (j+1)
  by_cases f : δ≤c.P*c.E
  · have u : ∀ i>c.tap (j+1),
        frame (frame (c.row n) δ) (c.P*c.E-δ) i=c.x i := by
      rw [←Ruler.add,Nat.add_sub_of_le f]
      exact z
    have m := margin h u b
    unfold ceilingAt bound;omega
  let t := δ-c.P*c.E
  have e : c.P*c.E+t=δ := by unfold t;omega
  obtain ⟨i,q,d,g⟩ := speed h t
  have y : Base (frame c.x t) (i-↑t) q := by
    intro x l
    rw [frame,d _ (by omega),show x+↑t-i=x-(i-↑t) by omega]
  have u : ∀ x>c.tap (j+1),frame (frame (c.row n) δ) 0 x=frame c.x t x := by
    intro x l
    rw [Ruler.origin,←e,Ruler.add]
    exact Ruler.same (a:=c.tap (j+1)+1) (fun k g => z _ (by omega)) t _ (by omega)
  have m := margin y u b
  unfold ceilingAt;omega

variable {e : Encoding} {w : Word}

theorem unknown (u : c.x=e.row w) (l : 2^(j+1)∣c.E+n) (r : 2*δ≤j)
    (g : Face (run c.x (c.P*n+δ)) (c.tap (j+1)+↑(c.P*n+δ:Nat))) :
    ↑j≤ceilingAt c (e.start w) := by
  have z := Queue.Flare.Back.past g.1
  rw [u] at z
  have h := extend z
  rw [←u] at h
  apply shifted h l _ r
  intro i a b
  rw [Clock.row,←Ruler.add,frame]
  exact g.2 _ (by omega) (by omega)

end Boundary
end Rule30.QueueVeto.FuseTrack
