import Rule30.ForwardBeatWindow

/-!
The first sample falls at the meeting itself. The second is four
rear units later. For a real stop this precedes even the first
comparison on the front clock.
-/
namespace Rule30.ForwardBeat
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open ForwardBounce (Desk coast level scale)
open ForwardRhythm (Edge Track End Hit Read last unit eight)
open ForwardLocal (now total rate)

def first (d : Nat) (e : Hit) := now d e.port.pose+budget d e.long

variable {p : Program} {d O n : Nat} {i : Int} {z : Edge} {x : Desk} {e : Hit}

theorem first_le (d : Nat) (e : Hit) : first d e≤now d (e.out d) := by
  unfold first Hit.out now
  simp only [coast,ForwardDuet.times]
  omega

theorem meeting (g : Track p O n [] z) (h : End p O true n x i)
    (l : Read (data p).length x i e) :
    let d := (data p).length
    let r := now d e.port.pose
    let s := r+4*budget d (unit n)
    Split d z r s z.stored ∧ e.port.pose.lag=z.port.pose.lag ∧
      r<s ∧ s<first d e ∧ see d e.port.pose r≠clear ∧ see d e.port.pose s=clear := by
  obtain ⟨_,m,_,a,_,k,_⟩ := h.stop
  obtain rfl := l.unique m
  obtain ⟨r,s,t,b,c,_⟩ := ForwardBeat.split g
  have u : e.port.pose.lag=z.port.pose.lag := by
    rw [k.delay,g.placed.delay,show level n []=3*n by simp [level,Queue.limit]]
    rfl
  have j := total (data p).length e.port.pose O
  rw [k.date,last,rate,u] at j
  rw [ForwardRhythm.empty_scale] at b c
  change budget _ _+now _ _=140*budget _ _+_ at j
  have v := g.early
  rw [ForwardRhythm.empty_scale] at v
  dsimp only
  refine ⟨?_,u,by omega,?_,?_,?_⟩
  · rw [show s=r+4*budget (data p).length (unit n) by omega,
      show r=now (data p).length e.port.pose by omega] at t
    exact t
  · rw [first,a,eight,rate _ 8,rate _ 8]
    omega
  · rw [see,Nat.sub_self]
    exact struck k
  rw [see,Nat.add_sub_cancel_left]
  exact nextPair k

theorem stop (g : Track p O n [] z) (h : End p O true n x i)
    (l : Read (data p).length x i e) :
    Inside (data p).length z e.port.pose (first (data p).length e) true := by
  obtain ⟨t,_,u,v,m,k⟩ := meeting g h l
  exact ⟨_,_,_,t,Nat.le_refl _,u,v,decide_eq_true ⟨m,k⟩⟩

end Rule30.ForwardBeat
