import Rule30.TrackToggleCell

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

theorem next (u : Word) (t : Nat) (x : Int) :
    read u (t+1) x=update (read u t (x-1)) (read u t (x+1))
      (run (input u) (t+1) x) (run (input u) (t+1) (x+1)) := rfl

/-- There is no traffic on the other parity or beyond the front. -/
theorem traffic (u : Word) (t : Nat) (x : Int) (f : (read u t x).left≠.void) :
    ∃a : Nat,0<a ∧ a≤t ∧ x+↑t=edge u+2*↑a := by
  induction t generalizing x with
  | zero => exact False.elim (f rfl)
  | succ t ih =>
    by_cases l : x=edge u+↑(t+1:Nat)
    · exact ⟨t+1,by omega,by omega,by omega⟩
    by_cases g : (read u t (x+1)).left=.void
    · rw [next,dark _ _ (darkAt u t _ (by omega)) g] at f;exact False.elim (f rfl)
    obtain ⟨a,w,e,q⟩ := ih _ g;exact ⟨a,w,by omega,by omega⟩

theorem blank (u : Word) (t : Nat) (x : Int) (f : x+↑t≤edge u) :
    (read u t x).near=false ∧ (read u t x).far=false := by
  induction t generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have g : (read u t (x+1)).left=.void := by
      apply Classical.byContradiction;intro h
      obtain ⟨_,_,_,_⟩ := traffic _ _ _ h;omega
    rw [next,dark _ _ (darkAt u t _ (by omega)) g]
    exact ih _ (by omega)

def cross (u : Word) (a k : Nat) := read u (a+k) (origin u a-↑k)

theorem first (u : Word) (a : Nat) :
    cross u (a+1) 0=update (cross u a 0) (read u a (origin u (a+1)+1))
      (raw u (a+1) 0) (run (input u) (a+1) (origin u (a+1)+1)) := by
  have l : raw u (a+1) 0=run (input u) (a+1) (origin u (a+1)) := by
    rw [raw,show delay 0=0 by rfl];simp
  simp only [cross,Nat.add_zero,Int.natCast_zero,Int.sub_zero,l]
  rw [next,show origin u (a+1)-1=origin u a by unfold origin;omega]

theorem later (u : Word) (a k : Nat) :
    cross u (a+1) (k+1)=update (cross u a (k+1)) (cross u (a+1) k)
      (raw u (a+1) (2*k+2)) (raw u (a+1) (2*k+1)) := by
  have p := TrackStripe.pair u (a+1) k
  unfold cross
  rw [p.1,p.2,show a+1+(k+1)=a+1+k+1 by omega,next,
    show origin u (a+1)-↑(k+1:Nat)-1=origin u a-↑(k+1:Nat) by unfold origin;omega,
    show origin u (a+1)-↑(k+1:Nat)+1=origin u (a+1)-↑k by unfold origin;omega,
    show a+(k+1)=a+1+k by omega]

end Rule30.TrackToggle
