import Rule30.ForwardJoinHeader

/-!
One pair sweeps west on 01 while the other moves east. Their
right cells have coordinates t−2−2h, where h counts west moves
only in the proof. The hardware can test a local coincidence.
-/
namespace Rule30.ForwardJoin
open Rotor.Front.Pair.Compass
open Queue (data code budget)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (Desk start)
open ForwardRhythm (Read Hit)
open ForwardWitness (bits walk finish)
open ForwardLocal (now)

def site (t h : Nat) : Int := (t:Int)-2-2*(h:Int)

def cross (t h k : Nat) (v : Bool) := signal (site t h) (site t k) v

def swept (x : Desk) (e : Hit) (t : Nat) := min (x.lag+t) e.port.pose.lag

def Scan (d : Nat) (x : Desk) (e : Hit) (h : Nat) :=
  ∃ t, t≤finish d x e ∧ cross (now d x+t) (swept x e t) h (bits x e t).2

def Ready (x : Desk) := 0<x.lag ∨ x.scene 0=true ∧ x.scene (-1)=false

variable {d t h k : Nat} {i : Int} {x : Desk} {e : Hit} {v : Bool}

theorem crosses : cross t h k v ↔ h=k ∧ v=false := by
  unfold cross signal site
  apply and_congr_left
  intro
  omega

theorem speed (x : Desk) (e : Hit) (u t : Nat) :
    let a := site (u+t) (swept x e t)
    let b := site (u+t+1) (swept x e (t+1))
    b-a=1 ∨ b-a= -1 := by
  dsimp only [site,swept]
  omega

theorem swept_end (r : Read d x i e) :
    swept x e (walk x e)=e.port.pose.lag := by
  have := r.1.2.count
  unfold swept walk
  omega

theorem safeStart (p : Program) (w : Word) :
    Ready (start (data p).length ((code p).row w)) := by
  right
  simpa only [start,ForwardDuet.entry,ForwardDelay.view,Int.add_zero,
    show (-2:Int)+ -1= -3 from rfl] using entry p w

theorem left (r : Read d x i e) (l : Ready x) :
    0<e.port.pose.lag ∧ ¬Scan d x e 0 := by
  have g := r.1.2
  have c := g.count
  have a : 0<e.port.pose.lag := by
    rcases l with u|⟨u,k⟩
    · omega
    have q {j n l} {y : Row} (f : ForwardLocal.Locate j x.scene n y l) : 0<n := by
      cases f with
      | right z => rw [u] at z;contradiction
      | left _ z => rw [k] at z;contradiction
      | go _ _ f => have := f.count;omega
    exact q g
  refine ⟨a,?_⟩
  rintro ⟨t,_,f⟩
  obtain ⟨b,j⟩ := crosses.mp f
  unfold swept at b
  have y : t=0 := by omega
  subst t
  rcases l with v|⟨v,_⟩
  · omega
  simp [bits,ForwardBeat.raw,ForwardDelay.zero,Ruler.origin,v] at j

end Rule30.ForwardJoin
