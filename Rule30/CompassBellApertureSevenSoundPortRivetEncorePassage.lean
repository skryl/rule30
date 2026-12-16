import Rule30.CompassBellApertureSevenSoundPortRivetEncore

/-! Exact histories through the common comparison row. The
operator change is a diagnostic only. On ordinary inputs the row
runs unedited. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Encore
open Reprise.Compact (low root change History Ends)
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

structure Passage (n : Nat) (y : Nat → Row) (t z : Nat) : Prop where
  shared : ∀u≤916,∀i≤Reprise.Compact.wall n,y u i=run (bare n) u i
  top : Top (y t) (low n+↑t) z
  later : ∀u,y (t+u)=run (y t) u

variable {n t z : Nat} {y : Nat → Row}

theorem beginAt (n : Nat) : Passage n (run (bare n)) 0 patch := by
  refine ⟨fun _ _ _ _=>rfl,?_,fun u=>by simp [run]⟩
  simpa [run] using surface n

theorem Passage.advance (h : Passage n y t z) (u : Nat) :
    Passage n y (t+u) (Ray.walk z u) := by
  refine ⟨h.shared,?_,?_⟩
  · rw [h.later,Int.natCast_add,←Int.add_assoc]
    exact Fork.advance h.top u
  intro v
  rw [Nat.add_assoc,h.later,h.later,run_add]

theorem Passage.switch (h : Passage n y t z) (j : Nat) (l : 1832≤j) :
    Passage n (change n y t j) t (z ^^^ 2^j) := by
  constructor
  · intro u a p b
    rw [change,←h.shared _ a _ b]
    split
    · rfl
    rename_i w
    conv => rhs;rw [show u=t+(u-t) by omega,h.later]
    apply light_cone
    intro i _ g
    rw [Sentry.flip,Tower.trial,if_neg (by unfold Reprise.Compact.low;omega)]
  · rw [change,if_neg (by omega),Nat.sub_self,run]
    exact Fork.switch h.top j
  intro u
  rw [change,change,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,Nat.sub_self,run]

theorem Passage.history (h : Passage n y 916 z) : History y := by
  refine ⟨?_,h.later⟩
  intro u a i
  rw [h.shared _ a _ (by unfold Reprise.Compact.wall Pin.base Pin.hops Pin.epoch;omega)]
  exact front n _ a i

theorem Passage.finish (h : Passage n y 916 z) : Ends n (y 916) z := by
  constructor
  · intro i
    rw [h.shared _ (by decide) _ (by omega),rear]
  have a := h.top
  rwa [show low n+↑(916:Nat)=Reprise.Compact.wall n+1 by unfold Reprise.Compact.low;omega] at a

def miss (n : Nat) := change n (run (bare n)) 124 2177
def later (n : Nat) := change n (run (bare n)) 882 2199
def both (n : Nat) := change n (miss n) 882 2199
def early (n : Nat) := change n (run (bare n)) 98 2214
def retry (n : Nat) := change n (early n) 882 2199
def lowGate (n : Nat) := change n (run (row n false)) 124 2177
def lowChild (n : Nat) := change n (run (row n false)) 882 2199
def lowBoth (n : Nat) := change n (lowGate n) 882 2199

def off := patch ^^^ 2^2219
def drop (z t i : Nat) := Ray.walk z t ^^^ 2^i

theorem neg (n : Nat) : Passage n (run (row n false)) 0 off := by
  have a := (beginAt n).switch 2219 (by decide)
  have f : change n (run (bare n)) 0 2219=run (row n false) := by
    funext i
    simp [change,row,run,show low n+2219=input n by unfold input Reprise.Compact.root;omega]
  rw [f] at a
  exact a

end Encore

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
