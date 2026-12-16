import Rule30.QueueVetoFuseTrackPhaseReturn

/-! A sufficiently deep, correctly phased Flare contact needs
only the western promise. The eastern bits and the voltage
itself follow from genuine moving clock ages. -/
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
namespace Phase
open Queue.Flare (bit)


def epoch (c : Clock) (j n k : Nat) := c.P*(n+West.delay j k)
def point (c : Clock) (j n k : Nat) := c.tap (j+1)+↑(epoch c j n k)
def Deep (c : Clock) (j : Nat) (start : Int) :=
  c.tap (j+1)+11<start-31*↑(c.P*c.E:Nat)
def Aligned (c : Clock) (j n k : Nat) :=
  40*(c.P*(c.E+(n+West.delay j k)))%143=39

variable {c : Clock} {j n k : Nat} {e : Encoding} {w v : Word}

theorem enough (l : c.d-e.start w+31*↑(c.P*c.E:Nat)+10≤↑j) :
    Deep c j (e.start w) := by
  have u := Boundary.ceiling c (j+1)
  unfold Deep;omega

theorem initial (u : c.x=e.row w)
    (h : Base (run c.x (epoch c j n k)) (point c j n k) 124) :
    Base c.x (e.start w)
      (124-40*↑(epoch c j n k)+(e.start w-c.tap (j+1))) := by
  have g := Queue.Flare.Back.past h
  rw [u] at g
  have t := Boundary.extend g
  unfold point at t
  rw [←u,show 124-71*↑(epoch c j n k)+(e.start w-
       (c.tap (j+1)+↑(epoch c j n k)-32*↑(epoch c j n k)))=
      124-40*↑(epoch c j n k)+(e.start w-c.tap (j+1)) by omega] at t
  exact t

theorem guard (u : c.x=e.row w) (a : c.E+n=age j v)
    (b : Deep c j (e.start w)) (d : Aligned c j n k)
    (h : Base (run c.x (epoch c j n k)) (point c j n k) 124) :
    Face (run c.x (epoch c j n k)) (point c j n k) ∧
      run c.x (epoch c j n k) (point c j n k)=v.headD true := by
  have g := initial u h
  have l := Boundary.returnAt c _ _ (Boundary.phased (k:=k) a)
  unfold Aligned at d
  rw [Nat.mul_add c.P,←epoch] at d
  unfold Deep at b
  refine ⟨⟨h,?_⟩,?_⟩
  · intro i y z
    unfold point at y z ⊢
    have t := Boundary.earlier g l (i-↑(epoch c j n k)) (by omega) (by omega)
    rw [Clock.row,frame,←epoch,Int.sub_add_cancel] at t
    rw [t];exact same (by omega)
  have t := earlier g l (returned a k) (by omega)
  rw [Clock.row,frame,←epoch] at t
  unfold point
  rw [t,same (j:=85) (by omega),show bit 85=false by decide +kernel,Bool.false_xor]

end Phase
end Rule30.QueueVeto.FuseTrack
