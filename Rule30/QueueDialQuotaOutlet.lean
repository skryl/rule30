import Rule30.QueueDialQuotaProgram

/-! A Duet controller can supply a Flare pulse or permanent shield. The two low cells next to the Duet outlet transfer the bit one site west in one final tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice slide slideRun)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks)
open Copper.GuardDuet (plate core span)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open HiddenTile.Ivy.Fifo (line takeOne tick)
local notation "program" => TrackSignal.table
set_option maxRecDepth 12000
set_option maxHeartbeats 90000


def cost (fs : List Map) := Copper.GuardDuet.span fs.length
def lengthAt (fs : List Map) := cost fs+1
def edge (fs : List Map) (k : Nat) := Lead.pin k+↑(cost fs)+37
def continuation (k : Nat) : Row := Copper.stitch (fun _ => false)
  (fun z => Lead.port (Lead.pin k) (Lead.pin k+z+2)) (-2) 1
def mask (fs : List Map) (k : Nat) :=
  Flare.Mill.slide (Copper.GuardDuet.plate (continuation k) fs (bits true true)) (↑(cost fs)-(Lead.pin k+1))
def Armed (x : Row) (fs : List Map) (k : Nat) := ∀i<edge fs k,x i=mask fs k i

variable {x : Row} {fs : List Map} {k : Nat}

theorem observation (h : Armed x fs k) (i : Int) (l : i≤2) :
    run x (cost fs) (Lead.pin k+1+i)=Copper.GuardDuet.out (continuation k)
      (Copper.GuardDuet.core fs (bits true true)) i := by
  rw [←Copper.GuardDuet.signal,frame,←show cost fs=Copper.GuardDuet.span fs.length from rfl]
  have f : run x (cost fs) (Lead.pin k+1+i)=run (mask fs k) (cost fs) (Lead.pin k+1+i) :=
    light_cone (fun z _ b => h z (by unfold edge;omega))
  rw [f,mask,slideRun,slide,show Lead.pin k+1+i+(↑(cost fs)-(Lead.pin k+1))=i+↑(cost fs) by omega]

theorem clear (k : Nat) : continuation k (-2)=false ∧ continuation k (-1)=false :=
  ⟨Copper.upper _ _ _ _ _ (by decide),Copper.upper _ _ _ _ _ (by decide)⟩

theorem lower (h : Armed x fs k) (i : Int) (l : i<0) :
    run x (cost fs) (Lead.pin k+1+i)=continuation k i := by
  rw [observation h _ (by omega)]
  exact Copper.GuardDuet.west _ (Copper.GuardDuet.holds _ _) (clear k).1 (clear k).2 i l

theorem result (h : Armed x fs k) :
    Lead.Entry (run x (lengthAt fs)) (Lead.pin k) (flag fs) := by
  have a := Copper.GuardDuet.holds fs (bits true true)
  constructor
  · intro i g
    have v : frame (continuation k) 1 (i-Lead.pin k-2)=Lead.port (Lead.pin k) i := by
      rw [continuation,Copper.lower _ _ _ _ _ (by omega),
          show Lead.pin k+(i-Lead.pin k-2)+2=i by omega]
    have z (d : Int) (b : d≤1) : run x (cost fs) (i+d)=continuation k (i-Lead.pin k-1+d) := by
      rw [←lower h _ (by omega),show Lead.pin k+1+(i-Lead.pin k-1+d)=i+d by omega]
    rw [lengthAt,run,Rule30.step,←v,frame,run,run,Rule30.step]
    have e := z 0 (by decide)
    rw [Int.add_zero,Int.add_zero] at e
    rw [show i-1=i+ -1 by omega,z _ (by decide),e,z _ (by decide),
      show i-Lead.pin k-2+↑(1:Nat)=i-Lead.pin k-1 by omega,
      show i-Lead.pin k-1+ -1=i-Lead.pin k-1-1 by omega]
  have e := (Copper.GuardDuet.code (continuation k) a).2.2.1
  rw [←observation h _ (by decide),Int.add_zero] at e
  have y := lower h (-2) (by decide)
  have z := lower h (-1) (by decide)
  rw [show Lead.pin k+1+ -2=Lead.pin k-1 by omega,(clear k).1] at y
  rw [show Lead.pin k+1+ -1=Lead.pin k by omega,(clear k).2] at z
  rw [lengthAt,run,Rule30.step,y,z,e,localRule];simp [flag]

theorem west (h : Armed x fs k) :
    Base x (Lead.pin k-169-32*↑(lengthAt fs)) (18-71*5-71*↑(lengthAt fs)) :=
  Flare.Back.past (Lead.away (result h))

theorem registers (h : Armed x fs k) (f g : List Map) (e : fs=f++g) :
    let t := Watched.Control.Motion.Duet.Sync.ticks f.length
    let i := Lead.pin k-1+↑(1056*g.length:Nat)
    run x t (i+4)=primary (compute f (bits true true)) ∧
      run x t (i+36)=Watched.Control.Motion.Duet.second (compute f (bits true true)) := by
  intro t i
  have near (r : Int) (l : r≤36) : i+r+↑t<edge fs k := by
    unfold i t edge cost Copper.GuardDuet.span Watched.Control.Motion.Duet.Sync.ticks
    rw [e,List.length_append]
    omega
  have p (r : Int) (l : r≤36) : run x t (i+r)=
      run (Copper.GuardDuet.plate (continuation k) fs (bits true true)) t
        (Copper.GuardDuet.offset fs.length g.length+r) := by
    have m : run x t (i+r)=run (mask fs k) t (i+r) :=
      light_cone (fun z _ b => h z (by have := near r l;omega))
    rw [m,mask,slideRun,slide,show i+r+(↑(cost fs)-(Lead.pin k+1))=
      Copper.GuardDuet.offset fs.length g.length+r by unfold i cost Copper.GuardDuet.offset;omega]
  rw [p 4 (by decide),p 36 (by decide)]
  exact Copper.GuardDuet.cells _ _ _ f g e

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
