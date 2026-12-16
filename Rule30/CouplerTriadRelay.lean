import Rule30.CouplerTriadListen

/-! A positive number of 143-cell relays normalizes every
successful input into the literal word 000. -/
namespace Rule30.Coupler.Triad
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge Field field locate)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

open QueueVeto.FuseLine (path ribbon front envelope)

def upper (a : Int) (n : Nat) := a+143*↑n

variable {x : Row} {a i : Int} {k n : Nat}

theorem lower (h : Ready x (upper a n)) : Ready x a := by
  intro i e
  rw [h _ (by unfold upper;omega)];apply same;unfold upper;omega

theorem unique {u v : Nat} (h : First x i u) (g : First x i v) : u=v := by
  rcases Nat.lt_trichotomy u v with l|l|l
  · exact False.elim (g.2 u l h.1)
  · exact l
  exact False.elim (h.2 v l g.1)

theorem reaches (h : Ready x (upper a n)) (e : FirstHigh x (upper a n) k) :
    FirstHigh x a (k+26*n) := by
  obtain ⟨u,d,g,_⟩ := timed h (i:=a-20) (by unfold upper;omega) (by unfold upper;omega) e
  have q := (occurs (lower h) (i:=a-20) (by omega) (by omega)).mp ⟨u,g.1⟩
  obtain ⟨j,w⟩ := firstHigh q
  obtain ⟨v,b,f,_⟩ := timed (lower h) (i:=a-20) (by omega) (by omega) w
  have := unique g f
  rwa [show k+26*n=j by unfold upper at d;omega]

theorem returns (h : Ready x (upper a n)) (e : FirstHigh x a k) :
    ∃j,k=j+26*n ∧ FirstHigh x (upper a n) j := by
  obtain ⟨u,_,g,_⟩ := timed (lower h) (i:=a-20) (by omega) (by omega) e
  have q := (occurs h (i:=a-20) (by unfold upper;omega) (by unfold upper;omega)).mp ⟨u,g.1⟩
  obtain ⟨j,w⟩ := firstHigh q
  have f := reaches h w
  refine ⟨j,?_,w⟩
  rcases Nat.lt_trichotomy k (j+26*n) with l|l|l
  · exact False.elim (f.2 k l e.1)
  · exact l
  exact False.elim (e.2 _ l f.1)

theorem tube (g : live x (a+6)) : word (run x 8) a 3=0 := by
  have v := path g 8
  rw [envelope,show front (a+6) 8=a by unfold front center;omega] at v
  have y : ∀w : Fin 32,(ribbon (8%26)).testBit w.val=true → w.val%8=0 := by decide +kernel
  rw [←Port.shrink (run x 8) a 5 3 (by decide)]
  exact y ⟨word (run x 8) a 5,short ..⟩ v.2

theorem normalized (h : Ready x (upper a n)) (l : 0<n)
    (e : FirstHigh x (upper a n) k) : word (run x (11*(k+26*n))) a 3=0 := by
  obtain ⟨u,d,_,g⟩ := timed h (i:=a+6) (by unfold upper;omega) (by unfold upper;omega) e
  rw [show 11*(k+26*n)=u+8 by unfold upper at d;omega,run_add]
  exact tube g

end Rule30.Coupler.Triad
