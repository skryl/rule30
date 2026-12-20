import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardResume
import Rule30.TrackSpoolSpindleAxleDialMeterProgram

/-!
Intervene on the actual high-phase input cell. The selected value
reaches the signed source and hence the q2 delay. No western item
or command is replaced in the intervention.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Zero (Pending)
open Ruler (frame)
open Bank (Mark)
set_option maxHeartbeats 1450000
set_option maxRecDepth 4900

def beam (x : Row) (T m : Nat) (w : ListOf) := Meter.mount x T (cap (chain m w))
def changed (x : Row) (u : Nat) (z : Int) (d : Bool) (s : Nat) :=
  frame (Reel.change (frame x u) z d) (s-u)
def actions (T m : Nat) (w : ListOf) := pads (Bank.gap T 0)++(lead++chain m w)

variable {x y : Row} {z j : Int} {u T L m s : Nat} {b d : Bool} {w : ListOf}

theorem same (h : Agree x y j) (u : Nat) (z : Int) (d : Bool) (s : Nat) :
    Agree (changed x u z d s) (changed y u z d s) j := by
  apply Agree.front
  intro i l
  rw [Reel.change,Reel.change,HiddenTile.Cascade.set,HiddenTile.Cascade.set,h.front _ _ l]

theorem lower (x : Row) (l : u≤s) (z : Int) (d : Bool) (r : j+2*↑(s-u:Nat)≤z+6) :
    Below (changed x u z d s) (frame x s) j := by
  intro i e
  have f : frame x s=frame (frame x u) (s-u) := by rw [←Ruler.add,Nat.add_sub_of_le l]
  rw [f,changed]
  apply light_cone
  intro a _ k
  rw [Reel.change,HiddenTile.Cascade.set,if_neg (by omega)]

theorem openTape (h : Mark x T u L z b) (w : ListOf) (m : Nat) (d : Bool) :
    Start (changed (beam x T m w) u z d T) 0 (Ruler.pulse (!d)) (actions T m w++[.op 0]) := by
  let p := cap (chain m w)
  have q := Meter.guard h.boot p
  have r := q.keep (T/12) (by omega)
  rw [show 12*(T/12)=T by have := q.aligned;omega] at r
  have a := h.place
  have f := Bank.distances T 0
  have e := lower (beam x T m w) h.early z d (j:=Dial.port T)
    (by unfold Dial.port Bank.fence at *;omega)
  have l := (Meter.stockReady x T p).copy (e.trans r)
  have c := same (x:=beam x T m w) (y:=x) (j:=Dial.port T)
    (fun _ _=>if_neg (by omega)) u z d T
  have g := addPads l (by unfold Dial.port Bank.port;omega) (Bank.gap T 0) (by
    intro i j u
    rw [c _ j]
    have b := Axle.left (h.change d) i (by unfold Dial.port Bank.port at *;omega)
    rwa [view,Int.zero_add] at b)
  rw [show Dial.port T+20*↑(Bank.gap T 0)=0 by unfold Dial.port Bank.port;omega] at g
  rw [actions,List.append_assoc,List.append_assoc]
  refine ⟨g,?_⟩
  intro i l
  rw [c _ (by unfold Dial.port Bank.port;omega)]
  exact (h.change d).1.reg i l

theorem scoreTape (l : 0≤count w d) (T m : Nat) :
    0-↑(cells (actions T m w))=site T m w.length ∧
    T+time (actions T m w) (Ruler.pulse (!d))=
      epoch T m w.length+wait (m*(count w d).toNat) (Meter.value w d) ∧
    finish (actions T m w) (Ruler.pulse (!d))=2 := by
  obtain ⟨c,a,t⟩ := Drive.score m w d
  obtain ⟨g,q,f⟩ := padsScore (Bank.gap T 0) (Ruler.pulse (!d))
  obtain ⟨i,k,v⟩ := plus (pads (Bank.gap T 0)) (lead++chain m w) (Ruler.pulse (!d))
  obtain ⟨o,r,p⟩ := plus lead (chain m w) (Ruler.pulse (!d))
  have e : (↑(m*(count w d).toNat):Int)=↑m*count w d := by
    rw [Int.natCast_mul,Int.toNat_of_nonneg l]
  rw [Int.mul_assoc 96,←e] at t
  rw [actions,i,k,v,q,g,f,o,r,p,c,show cells lead=652 by rfl,
    show finish lead (Ruler.pulse (!d))=key d by cases d <;> rfl,
    show time lead (Ruler.pulse (!d))=Bank.beginTime by cases d <;> rfl]
  refine ⟨?_,?_,a⟩
  · unfold site register Bank.register Bank.start Bank.port
    omega
  unfold epoch beginAt Bank.beginAt wait
  omega

theorem sent (h : Mark x T u L z b) (m : Nat) (l : 0≤count w d) :
    Pending (changed (beam x T m w) u z d T) (site T m w.length)
      (time (actions T m w) (Ruler.pulse (!d))) true := by
  have p := openTape h w m d
  obtain ⟨a,_,q⟩ := scoreTape l T m
  have g := whole (actions T m w) p
  have r := Start.skip (actions T m w) p
  have f := head (n:=0) (cut (actions T m w) p.tape)
  rw [a] at g f
  rw [a,q] at r
  exact Zero.pending ⟨g,f,r.reg⟩

theorem sentAt (h : Mark x T u L z b) (l : 0≤count w d)
    (q : T≤s) (a : 12∣s) (r : s≤epoch T m w.length) :
    Pending (changed (beam x T m w) u z d s) (site T m w.length)
      (epoch T m w.length-s+wait (m*(count w d).toNat) (Meter.value w d)) true := by
  have e := (scoreTape l T m).2.1
  have f := sent h m l
  rw [show time (actions T m w) (Ruler.pulse (!d))=
      (s-T)+(epoch T m w.length-s+wait (m*(count w d).toNat)
        (Meter.value w d)) by omega] at f
  have g := f.wait (by have := h.boot.2.1;unfold Station.Beats at this;omega)
  rw [changed,←Ruler.add,show T-u+(s-T)=s-u by have := h.early;omega] at g
  exact g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
