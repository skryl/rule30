import Rule30.QueueVetoFuseTrackWire
import Rule30.TrackVoltageRaw

/-! Attach the receiver to the original voltage ray. A candidate
command index and elapsed count are supplied. Neither the probe
value nor a classification of the pending word is supplied. -/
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

structure Trial where
  P : Word
  w : Word
  j : Nat
  u : Nat

namespace Trial

variable (a : Trial)

def ref := Span.clock a.P
def epoch := age 0 (Weave.input a.w)
def lag := a.u+2^a.j
def ticks := a.ref.P*a.lag
def site := siteAt a.ticks
def pin := a.site-↑a.ticks
def shift := Span.ray a.P a.j-a.pin
def raw := slide (a.ref.row a.epoch) a.shift
def plate : Row := fun i => if i<a.site then Queue.Flare.bit (124+(i-a.site))
    else run a.raw a.ticks i
def seed := repair a.raw a.ticks (a.site-1) a.plate

theorem prepared :
    run a.seed a.ticks=a.plate ∧
    ∀ v≤a.ticks,∀ i>a.site-1-↑a.ticks+↑v,run a.seed v i=run a.raw v i := by
  exact restore (fun i l => by rw [plate,if_neg (by omega)])

theorem base : Base (run a.seed a.ticks) a.site 124 := by
  intro i l
  rw [a.prepared.1,plate,if_pos l]

theorem exterior : Base a.seed (-58) 47 := by
  intro i l
  have z := Queue.Flare.Back.past a.base i (by unfold site siteAt;omega)
  rw [z];exact same (by unfold site siteAt;omega)

theorem pinPos : 0<a.pin := by unfold pin site siteAt;omega

theorem first (i : Int) (l : a.pin≤i) :
    a.seed i=a.ref.row a.epoch (i+a.shift) := by
  have g := a.prepared.2 0 (Nat.zero_le _) i (by unfold pin at l;omega)
  rw [run,run,raw,slide] at g
  exact g

theorem east (t : Nat) (i : Int) (l : a.pin≤i) :
    frame a.seed t i=frame (a.ref.row a.epoch) t (i+a.shift) := by
  have q : ∀ i≥a.pin,a.seed i=a.raw i := by
    intro r k
    rw [raw,slide,a.first r k]
  rw [Ruler.same q t _ l,frame,frame,raw,slideRun,slide]
  congr 1;omega

theorem rows (n : Nat) (i : Int) (l : a.pin≤i) :
    frame a.seed (a.ref.P*n) i=a.ref.row (a.epoch+n) (i+a.shift) := by
  rw [a.east _ _ l,←Clock.add]

theorem contact (v : Word) (h : a.epoch+a.u=age a.j v) :
    run a.seed a.ticks a.site=v.headD true := by
  have z := a.rows a.lag a.pin (Int.le_refl _)
  rw [frame,show a.pin+↑(a.ref.P*a.lag:Nat)=a.site by unfold pin ticks;omega,
    lag,←Nat.add_assoc,h,Clock.add,show a.pin+a.shift=Span.ray a.P a.j by unfold shift;omega] at z
  exact z.trans (Beacon.voltage a.P a.j v)

theorem bound (j : Nat) : a.ref.tap j+↑j<0 := by
  induction j with
  | zero => simpa using Beacon.west a.P 0
  | succ j ih => have := a.ref.decrease j;omega

theorem gap (l : 10≤a.j) (v : Word) (h : a.epoch+a.u=age a.j v) :
    Ready a.seed a.ticks := by
  refine ⟨a.base,?_⟩
  change ∀ i,a.site<i → i≤a.site+11 → run a.seed a.ticks i=false
  intro i b c
  let r := i-↑a.ticks
  have d : a.pin<r := by unfold r pin;omega
  have e : a.ref.tap (a.j+1)<r+a.shift := by
    change a.ref.tap (a.j+1)<r+(a.ref.tap (a.j+1)-a.pin)
    omega
  have f : r+a.shift<0 := by
    have w := a.bound (a.j+1)
    change r+(a.ref.tap (a.j+1)-a.pin)<0
    unfold r pin;omega
  have k : age a.j v+2^a.j=0+2^(a.j+1)*(body v+3) := by
    rw [age,Nat.pow_succ,Nat.mul_assoc,show 2*(body v+3)=2*body v+5+1 by omega,
      Nat.mul_succ (2^a.j) (2*body v+5),Nat.zero_add]
  have z := a.rows a.lag r (by omega)
  rw [frame,show r+↑(a.ref.P*a.lag:Nat)=i by unfold r ticks;omega,
      lag,←Nat.add_assoc,h,k,Clock.periodic _ _ _ _ _ e,Clock.zero] at z
  exact z.trans ((Span.train a.P).start.2 _ f)

end Trial
end Rule30.QueueVeto.FuseTrack
