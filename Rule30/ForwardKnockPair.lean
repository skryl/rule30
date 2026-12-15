import Rule30.ForwardBeat

/-!
During all outputs of one command the front stays on the pair
reached while reading its one. Both cells repeat after four front
units. At least two ranks of separation guarantee a raw 01.
-/
namespace Rule30.ForwardKnock
open Rotor.Front.Pair.Compass
open Queue (panel data budget)
open Pulse (Word)
open CTS (Program)
open ForwardRhythm (unit Hit Ready Active)
open ForwardBounce (Desk coast depth level scale AtLevel)
open ForwardEdge (At index)
open ForwardBeat (raw clear Above)
open ForwardLocal (lag)
open ForwardDuet (distance)

def Held (p : Program) (n : Nat) (x : Desk) :=
  x.lag=(-2-(panel p).tap (3*n)).toNat/2

variable {p : Program} {O n d t j T : Nat} {w : Word} {x : Desk} {e : Hit}

theorem held (g : At p O e.port (depth n (true::w)) T) :
    Held p (n+1) (e.out d) := by
  change e.port.pose.lag=_
  rw [g.delay]
  rfl

theorem Held.coast (h : Held p n x) (d t : Nat) : Held p n (coast d x t) := h

theorem Held.early (h : Held p n x) (a : 3*n+2≤j) :
    x.lag<(-2-(panel p).tap j).toNat/2 := by
  have l := (panel p).decreasing (show 3*n<3*n+1 by omega)
  have k := (panel p).decreasing (show 3*n+1<j by omega)
  have f := (panel p).geometry (3*n)
  have z : (panel p).source= -2 := rfl
  rw [h]
  omega

theorem Held.same (h : Held p n x) (g : Ready p O x) (u m : Nat) :
    raw x (u+4*budget (data p).length (unit n)*m)=raw x u := by
  have k : Above p n [] x := by
    rw [Above,show level n []=3*n by simp [level,Queue.limit],ForwardPulse.rail]
    have v := h.early (Nat.le_refl _)
    omega
  rw [←ForwardRhythm.empty_scale]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,k.same g,ih]

theorem Held.open (h : Held p n x) (g : Ready p O x)
    (f : AtLevel (O+x.time+t) j) (l : 3*n+2≤j) :
    raw x (budget (data p).length t)=clear := by
  obtain ⟨_,_,_,k⟩ := g
  have v := ForwardBeat.openPair p f _ (h.early l)
  rw [raw,k,ForwardDelay.along,Nat.add_comm x.lag]
  have a : Ruler.frame ((panel p).stream (O+x.time)) (budget (data p).length t)=
      (panel p).stream (O+x.time+t) := (panel p).clock ..
  unfold ForwardDelay.view ForwardEdge.film at *
  rw [Ruler.add,a,v.1,v.2]
  rfl

end Rule30.ForwardKnock
