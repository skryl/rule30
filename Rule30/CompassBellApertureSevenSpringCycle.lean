import Rule30.CompassBellApertureSevenSpringProbe

namespace Rule30.Watched.Control.Seven.Edge.Spring
open FeedRail
open Twist (Command half)
open Ripple (keep)

def period (g : Command) := slot keep ++ slot g
def drum (g : Command) := Motion.Loop.loop (period g)
def other (g : Command) := Motion.compile (slot g) (drum g)
def seeds : Nat := 0x77c657c1
def initial (g : Command) (b : Bool) := build (drum g) (half b seeds)

private theorem slotSize (g : Command) :
    Motion.width (slot g)=75 ∧ Motion.time (slot g)=280 := by
  have f : Motion.width (tour 40)=0 ∧ Motion.time (tour 40)=280 := by decide +kernel
  obtain ⟨a,b,_⟩ := Motion.join (load g) (tour 40) alternating 0
  rw [slot,a,b,f.1,f.2]
  exact ⟨rfl,rfl⟩

theorem lengths (g : Command) :
    Motion.width (period g)=150 ∧ Motion.time (period g)=560 := by
  obtain ⟨a,b,_⟩ := Motion.join (slot keep) (slot g) alternating 0
  obtain ⟨u,v⟩ := slotSize keep
  obtain ⟨w,z⟩ := slotSize g
  rw [period,a,b,u,v,w,z]
  exact ⟨rfl,rfl⟩

theorem closed (g : Command) : Motion.compile (slot keep) (other g)=drum g := by
  have h : 0<Motion.width (period g) := by rw [(lengths g).1];decide
  have p := Motion.Loop.close h
  rw [period,(Motion.join _ _ _ 0).2.2.1] at p
  exact p

theorem fresh : Onward seeds := by unfold Onward;decide +kernel

theorem start (g : Command) (b : Bool) : Ready (drum g) b (initial g b) :=
  ⟨_,fresh,rfl⟩

theorem fixed (g : Command) :
    ∃ a p : Nat, ∃ gt : 0<p, a+p≤710+2^1120 ∧
      ∀ (x : Code Nat) (w : List Bool),
        (Motion.Loop.code (period g) a p gt x).row w=build (drum g) (x w) := by
  obtain ⟨l,y,w,v⟩ := valid fresh keep false
  have t := (valid w g (Twist.next keep false)).1
  have u : Motion.legal (period g) (half false seeds)=true := by
    rw [period,(Motion.join _ _ alternating _).2.2.2.2,v,l,t]
    rfl
  have r := lengths g
  have h := Motion.Loop.fixed (by omega) (by omega) u
  rw [Motion.Loop.margin,r.1,r.2] at h
  obtain ⟨a,p,pos,bound,f⟩ := h
  refine ⟨a,p,pos,?_,?_⟩
  · rw [show 560+150=710 by decide,show 2*560=1120 by decide] at bound
    exact bound
  intro x w
  rw [f,Motion.Loop.source,drum]

variable {s : Row} {b : Bool} {g : Command}

theorem Ready.first (h : Ready (drum g) b s) :
    Ready (Motion.compile (slot keep) (other g)) b s := by rw [closed];exact h

theorem Ready.second (h : Ready (drum g) b s) (e : Bool) :
    Ready (Motion.compile (slot g) (drum g)) (b ^^ e) (spend s e) :=
  h.first.consume e

def advance (s : Row) (e : Bool) := shift 75 (run (spend s e) 280)

theorem Ready.cycle (h : Ready (drum g) b s) (e : Bool) :
    Ready (drum g) (Twist.next g (b ^^ e)) (advance s e) :=
  (h.second e).play

theorem advance_eq (s : Row) (e : Bool) :
    advance s e=shift 150 (run (replace e (run s 28) (-1)) 532) := by
  rw [advance,spend,moved,←shifts,←run_add]

end Rule30.Watched.Control.Seven.Edge.Spring
