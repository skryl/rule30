import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoEndless

/-!
On each ordinary poll the low bit and the high bit are written
at ages one and two. On each hold the new direction is visible
at age one. A false terminal encountered during an update adds
one extra unit, independently of the prior count and direction.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Packet (Has evolve)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600

def direction (z : Row) (k : Nat) := Rule30.run (poll z k) 1 (site k+2)
def low (z : Row) (k : Nat) := Rule30.run (poll z k) 1 (site k+3)
def high (z : Row) (k : Nat) := Rule30.run (poll z k) 2 (site k+2)

theorem logic (s : Pulse.State) (r v : Bool) :
    let b := bits s r v
    b.testBit 3=gap s r v ∧
    b.testBit 4=s.en ∧
    ((evolve b 1).testBit 2).toNat + 2*((evolve b 2).testBit 0).toNat =
      (s.value+Pulse.amount s+(gap s r v).toNat)%4 := by
  rcases s with ⟨p,u,d,a⟩
  revert p u d a r v
  decide +kernel

variable {z : Row} {k n : Nat} {s : Pulse.State} {v : Bool}

theorem Loaded.writes (h : Loaded z s n v) (l : k≤n) :
    let a := exec s k
    pin z k=gap a (decide (k=n)) v ∧ enabled z k=a.en ∧
    out z k=(a.value+Pulse.amount a+(pin z k).toNat)%4 := by
  have u := h.atVisit l
  obtain ⟨b,e,r⟩ := logic (exec s k) (decide (k=n)) v
  have a := Dial.advance (b:=3) u 1 (by decide) 2 (by decide)
  have c := Dial.advance (b:=1) u 2 (by decide) 0 (by decide)
  rw [Ruler.frame,show site k+↑(2:Nat)+↑(1:Nat)=site k+3 by omega] at a
  rw [Ruler.frame,show site k+↑(0:Nat)+↑(2:Nat)=site k+2 by omega] at c
  have q : pin z k=gap (exec s k) (decide (k=n)) v := (u 3 (by decide)).symm.trans b
  refine ⟨q,(u 4 (by decide)).symm.trans e,?_⟩
  rw [out,Pulse.written,←a,←c,q]
  exact r

theorem Read.state (h : Read z k s) :
    enabled z k=s.en ∧ dir z k=s.dir ∧ value z k=s.value ∧
    low z k=(op s).lo ∧ high z k=(op s).hi ∧ out z k=(op s).value := by
  obtain ⟨_,d,_,_,e,l,u⟩ := Pulse.sites h
  obtain ⟨a,c⟩ := Pulse.operation h
  exact ⟨e,d,a,l,u,c.trans (Pulse.count s).1.symm⟩

theorem Read.hold (h : Read z k s) (b : s.en=false) :
    direction z k=(op s).dir := by
  have q := Dial.advance (b:=3) h 1 (by decide) 1 (by decide)
  rw [Ruler.frame,show site k+↑(1:Nat)+↑(1:Nat)=site k+2 by omega] at q
  refine q.symm.trans ?_
  rcases s with ⟨p,u,d,a⟩
  change p=false at b
  subst p
  clear q h
  revert u d a
  decide +kernel

theorem Read.reread (h : Read z k s) (g : Read z (k+1) (op s)) :
    low z k=poll z (k+1) (site (k+1)+2) ∧
    high z k=poll z (k+1) (site (k+1)) ∧
    out z k=value z (k+1) ∧
    (s.en=false → direction z k=dir z (k+1)) := by
  obtain ⟨_,_,_,a,b,c⟩ := h.state
  obtain ⟨u,d,v,_⟩ := Pulse.sites g
  exact ⟨a.trans v.symm,b.trans u.symm,c.trans g.state.2.2.1.symm,fun e=>(h.hold e).trans d.symm⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
