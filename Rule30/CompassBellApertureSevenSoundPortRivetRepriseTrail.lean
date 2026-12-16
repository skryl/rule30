import Rule30.CompassBellApertureSevenSoundPortRivetRepriseCheck

/-! A perturbation can erase one downstream consequence of the
first retry while preserving the entire moving band needed to
authenticate the next command. Track a second edit separately
to test whether that later command still controls delivery. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Compact
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

def change (n : Nat) (y : Nat → Row) (t j i : Nat) :=
  if i<t then y i else run (Sentry.flip (y t) (low n+↑t+↑j)) (i-t)

structure Track (n : Nat) (y : Nat → Row) (t z : Nat) : Prop where
  shared : ∀u≤916,∀p≤wall n,y u p=run (seed n) u p
  exposed : Top (y t) (low n+↑t) z
  onward : ∀u,y (t+u)=run (y t) u

variable {n : Nat} {y : Nat → Row} {t z : Nat}

theorem baseTrack (n : Nat) : Track n (run (seed n)) 0 patch := by
  refine ⟨fun _ _ _ _=>rfl,?_,fun u=>by simp [run]⟩
  simpa [run] using surface n

theorem Track.advance (h : Track n y t z) (u : Nat) :
    Track n y (t+u) (Ray.walk z u) := by
  refine ⟨h.shared,?_,?_⟩
  · rw [h.onward,Int.natCast_add,←Int.add_assoc]
    exact Fork.advance h.exposed u
  intro v
  rw [Nat.add_assoc,h.onward,h.onward,run_add]

theorem Track.switch (h : Track n y t z) (j : Nat) (l : 1832≤j) :
    Track n (change n y t j) t (z ^^^ 2^j) := by
  constructor
  · intro u a p b
    rw [change,←h.shared _ a _ b]
    split
    · rfl
    rename_i w
    conv => rhs;rw [show u=t+(u-t) by omega,h.onward]
    apply light_cone
    intro i _ g
    rw [Sentry.flip,Tower.trial,if_neg (by unfold low;omega)]
  · rw [change,if_neg (by omega),Nat.sub_self,run]
    exact Fork.switch h.exposed j
  intro u
  rw [change,change,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,Nat.sub_self,run]

theorem Track.history (h : Track n y 916 z) : History y := by
  refine ⟨?_,h.onward⟩
  intro u a i
  rw [h.shared _ a _ (by unfold wall Pin.base Pin.hops Pin.epoch;omega)]
  exact (Compact.history n).front _ a i

theorem Track.finish (h : Track n y 916 z) : Ends n (y 916) z := by
  constructor
  · intro i
    rw [h.shared _ (by decide) _ (by omega),landed]
  have a := h.exposed
  rwa [show low n+↑(916:Nat)=wall n+1 by unfold low;omega] at a

variable (n : Nat)

def erase := change n (run (seed n)) 869 2174
def double := change n (erase n) 882 2199
def scar := Ray.walk (Ray.walk patch 869 ^^^ 2^2174) 13

theorem erased : Track n (erase n) 882 scar :=
  (((baseTrack n).advance 869).switch 2174 (by decide)).advance 13

theorem twice : Track n (double n) 882 (scar ^^^ 2^2199) :=
  (erased n).switch 2199 (by decide)

set_option maxRecDepth 6000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
set_option Elab.async false

private theorem erasedCheck : Valid (Ray.walk scar 34) 1 171 sends := by decide +kernel
private theorem twiceCheck : Valid (Ray.walk (scar ^^^ 2^2199) 34) 2 367 sleeps := by decide +kernel

theorem delayed : Heard (erase n) (127508+1677*n) := by
  have t := (erased n).advance 34
  rw [show 127508+1677*n=loss n 1 171 by unfold loss stations;omega]
  exact t.history.send t.finish (by decide : 1≤52) erasedCheck

theorem blocked : Steady (double n) := by
  have t := (twice n).advance 34
  exact t.history.hush t.finish (by decide : 2≤52) twiceCheck

end Reprise.Compact

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
