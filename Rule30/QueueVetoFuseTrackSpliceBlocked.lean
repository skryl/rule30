import Rule30.QueueVetoFuseTrackSpliceTransfer

/-! At a synchronized odd return, the moving raw tap cannot have
a pristine western Flare half beyond an explicit command rank.
No phase, receiver design or eastern layout is assumed. -/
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
namespace Splice
open Queue.Flare (bit)


variable {c : Clock} {e : Encoding} {w : Word} {j n m δ : Nat}

def Front (c : Clock) (j n δ : Nat) :=
  let t := c.P*n+δ
  ∃ p,Base (run c.x t) (c.tap (j+1)+↑t) p

theorem returned (a : c.E+n=2^(j+1)*(2*m+1)) :
    ∀ i≥c.tap (j+1),frame (edit (c.row n) (c.tap (j+1))) (c.P*c.E) i=c.x i := by
  intro i l
  have g := change (c.row n) (c.tap (j+1)) (c.P*c.E)
  by_cases d : i=c.tap (j+1)
  · rw [d,g.1,←Clock.add,Nat.add_comm n,a,←Nat.zero_add (2^(j+1)*(2*m+1)),
      Clock.stride,Clock.zero,decide_eq_true (by omega : (2*m+1)%2=1)]
    simp
  rw [g.2 _ (by omega)]
  exact Boundary.returnAt c n j ⟨_,a⟩ _ (by omega)

theorem restricted (u : c.x=e.row w) (a : c.E+n=2^(j+1)*(2*m+1))
    (g : 13∣c.P*(c.E+n)) (h : Front c j n δ) :
    let z := e.start w-c.tap (j+1)-183
    3*z≤23*↑(c.P*c.E:Nat)+79 ∨ 2*z≤3*↑δ+6 := by
  dsimp only
  obtain ⟨p,f⟩ := h
  have v := Queue.Flare.Back.past f
  rw [u] at v
  have y := Boundary.extend v
  rw [←u] at y
  have b : Base c.x (e.start w)
      (p-40*↑(c.P*n+δ:Nat)+(e.start w-c.tap (j+1))) := by
    apply y.phase
    omega
  by_cases z : 3*(e.start w-c.tap (j+1)-183)≤23*↑(c.P*c.E:Nat)+79
  · exact .inl z
  right
  apply Int.le_of_not_gt
  intro k
  have r := enter f b (returned a) (by omega) k
  have v := moving b r (by rw [Nat.mul_add] at g;omega)
  omega

def ceiling (c : Clock) (a : Int) :=
  max (c.d-a+181+(23*↑(c.P*c.E:Nat)+79)/3) (4*(c.d-a)+736)

theorem bounded (u : c.x=e.row w) (a : c.E+n=2^(j+1)*(2*m+1))
    (g : 13∣c.P*(c.E+n)) (h : Front c j n δ) (l : 2*δ≤j) :
    ↑j≤ceiling c (e.start w) := by
  have z := restricted u a g h
  have d := Boundary.ceiling c (j+1)
  unfold ceiling;omega

end Splice
end Rule30.QueueVeto.FuseTrack
