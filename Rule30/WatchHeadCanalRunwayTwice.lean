import Rule30.WatchHeadCanalRunwayInputs

/-! Two single-site changes at independently specified dates.
The second date and tap refer to the intact trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Fast (Top)
open Compass.Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def twice (n : Nat) (w : Word) (t j u k : Nat) :=
  flip (run (edit n w t j) u) (root n+↑k+↑(t+u:Nat))

def revised (w : Word) (t j u k : Nat) :=
  Ray.walk (updated w t j) u ^^^ 2^(66296+k)

variable (n : Nat) (w : Word)

theorem secondRow (t j u : Nat) :
    Top (run (edit n w t j) u) (start n+↑(t+u:Nat))
      (Ray.walk (updated w t j) u) := by
  have p := Fork.switch (Fork.advance (allBits n w) t) (66296+j)
  rw [show start n+↑t+↑(66296+j:Nat)=root n+↑j+↑t by unfold start;omega] at p
  rw [show start n+↑(t+u:Nat)=start n+↑t+↑u by omega]
  exact Fork.advance p u

theorem twiceReached {t u d : Nat} (j k : Nat) (h : t+u+d=33148) :
    Reached n (run (twice n w t j u k) d) (Ray.walk (revised w t j u k) d) := by
  constructor
  · intro i l
    have p := (changed n w (t:=t) (u:=u+d) j (by omega)).1 i l
    rw [run_add] at p
    rw [←p]
    apply light_cone
    intro m _ r
    unfold endAt at l
    rw [twice,flip,trial,if_neg (by unfold root;omega)]
  have p := Fork.switch (secondRow n w t j u) (66296+k)
  rw [show start n+↑(t+u:Nat)+↑(66296+k:Nat)=root n+↑k+↑(t+u:Nat) by unfold start;omega] at p
  have q := Fork.advance p d
  rw [show start n+↑(t+u:Nat)+↑d=start n+↑(33148:Nat) by omega,date] at q
  exact q

theorem altered (t j u k : Nat) :
    run (edit n w t j) u (root n+↑k+↑(t+u:Nat))=
      (Ray.walk (updated w t j) u).testBit (66296+k) := by
  have p := secondRow n w t j u (66296+k)
  rw [show start n+↑(t+u:Nat)+↑(66296+k:Nat)=root n+↑k+↑(t+u:Nat) by unfold start;omega] at p
  exact p

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
