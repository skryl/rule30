import Rule30.WatchHeadLiftMarker

/-!
The same leading pulse brings the seven-site alarm to every 14-cell
window sufficiently far to the left. The detector has eight possible
starts for the same word and never needs a phase counter.
-/
namespace Rule30.HeadLift
open Packet Ruler
open HeadFuse (Pair)

def Spot (x : Row) (y : Int) (t : Nat) :=
  ∃ j,y≤j ∧ j≤y+7 ∧ alarm.present x t j

def station (d : Nat) : Int := -80-↑d

namespace Wave

/-- A lower bound on the physical location of a certified packet
while the specified window has seen no alarm. -/
def Safe (y : Int) (n t i : Nat) :=
  y+↑(barrier i)≤cut (n+1)+↑t+42

variable {b : Pair} {n t i : Nat} {y : Int}

theorem Pulse.moves (h : Pulse b n t i) (a : Safe y n t i)
    (miss : ¬Spot (input b) y t) (m d : Nat) (s : scope i m d=true) :
    y+↑(barrier m)+↑d≤cut (n+1)+↑t+43 := by
  unfold Safe at a
  rw [scope,decide_eq_true_eq] at s
  rcases s with u|⟨small,l,r,e⟩
  · omega
  apply Classical.byContradiction
  intro bad
  let j := cut (n+1)+↑t+↑(probe i)
  apply miss
  refine ⟨j,by unfold j;omega,by unfold j;omega,?_⟩
  rw [present]
  have w : Has (frame (input b) t) (j-↑t) 7 (cells i >>> probe i) := by
    intro k z
    rw [Nat.testBit_shiftRight,h.2.2.2.2 _ (by omega),
      show cut (n+1)+↑(probe i+k:Nat)=j-↑t+↑k by unfold j;omega]
  exact w.replace (Nat.le_refl _) e

theorem Pulse.safeBand {b : Pair} {n t i : Nat} (h : Pulse b n t i)
    (a : Safe y n t i) (miss : ∀ u,t≤u → u+age i<t+29 → ¬Spot (input b) y u) :
    ∃ r k,r+age i≤t+29 ∧ Pulse b (n+1) r k ∧ Safe y (n+1) r k := by
  have m := (data h.2.1).1.2.2.2.1
  have no := miss t (Nat.le_refl _) (by omega)
  rcases h.guardedTick with ⟨j,p,g,v,_⟩|⟨_,j,_,p,g,_⟩
  · have tick := h.moves a no _ _ g
    have ok : Safe y n (t+1) j := by unfold Safe;omega
    obtain ⟨r,k,l,d,e⟩ := p.safeBand ok (fun u l r => miss _ (by omega) (by omega))
    exact ⟨_,_,by omega,d,e⟩
  have e := h.moves a no _ _ g
  refine ⟨_,_,by omega,p,?_⟩
  unfold Safe cut at *
  omega
termination_by 28-age i
decreasing_by
  have bound := (data p.2.1).1.2.2.2.1
  omega

theorem unreported (h : b.high=true) (d m : Nat)
    (miss : ∀ u<95+29*m,¬Spot (input b) (station d) u) :
    ∃ t i,t≤95+29*m ∧ Pulse b (m+2) t i ∧ Safe (station d) (m+2) t i := by
  induction m with
  | zero =>
    refine ⟨_,_,Nat.le_refl _,issued b h,?_⟩
    unfold Safe station cut
    rw [show barrier 0=16 by decide +kernel]
    omega
  | succ m ih =>
    obtain ⟨t,i,l,a,y⟩ := ih (fun u r => miss u (by omega))
    obtain ⟨r,k,s,w,v⟩ := a.safeBand y (fun u _ g => miss u (by omega))
    exact ⟨_,_,by omega,w,v⟩

end Wave

theorem delivered (b : Pair) (h : b.high=true) (d : Nat) :
    ∃ t<95+29*(71+d),Spot (input b) (station d) t := by
  apply Classical.byContradiction
  intro m
  obtain ⟨t,i,l,_,s⟩ := Wave.unreported h d (71+d)
    (fun u g a => m ⟨u,g,a⟩)
  unfold Wave.Safe station cut at s
  omega

theorem delay (b : Pair) (d t : Nat) (l : t≤d) :
    ¬Spot (input b) (station d) t := by
  rintro ⟨j,u,v,a⟩
  have no := silence HeadFuse.idle (by decide) t j
  rw [present] at a no
  apply no
  intro k e
  rw [a k e]
  apply light_cone
  intro p _ g
  have s : p<cut 0 := by unfold station cut at *;omega
  rw [input,input,if_pos s,if_pos s]

theorem window (b : Pair) (d : Nat) :
    (∃ t,Spot (input b) (station d) t) ↔ b.high=true := by
  constructor
  · rintro ⟨t,j,_,_,a⟩
    exact (somewhere b).mp ⟨_,_,a⟩
  intro h
  obtain ⟨t,_,g⟩ := delivered b h d
  exact ⟨t,g⟩

theorem firstWindow (b : Pair) (h : b.high=true) (d : Nat) :
    ∃ t,d<t ∧ t<95+29*(71+d) ∧ Spot (input b) (station d) t ∧
      ∀ u<t,¬Spot (input b) (station d) u := by
  obtain ⟨r,l,g⟩ := delivered b h d
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases e : ∃ u<r,Spot (input b) (station d) u
    · obtain ⟨u,a,c⟩ := e
      exact ih u a (by omega) c
    have a : ¬r≤d := fun q => delay b d r q g
    exact ⟨r,by omega,l,g,fun u v c => e ⟨u,v,c⟩⟩

end Rule30.HeadLift
