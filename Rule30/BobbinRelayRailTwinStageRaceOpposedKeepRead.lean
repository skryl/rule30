import Rule30.BobbinRelayRailTwinStageRaceOpposedKeepRun

/-!
In each rear period trit four has a low bit. Both terminal
markers have a high bit in that position. One schedule therefore
recovers the exact rear count in either branch. The ordinary
forward dates for these inverse observations are exponential.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x s : Tape} {n i j r d : Nat} {b : Bool}

theorem rearBit (h : At x (n+1) (train pulse (marker b) j)) (l : r≤j) :
    passes x (15*r+5) n=(r==j) := by
  have peek {x : Tape} {u : Trace} (g : At x (n+1) u) {q : Carry} (e : u=u.take 4++q::u.drop 5) :
      passes x (u.take 4).length.succ n=q.bit := by
    rw [e] at g
    have z := (At.take (a:=u.take 4) (b:=q::u.drop 5) g).2
    exact congrArg Carry.bit (show state (passes x (u.take 4).length) (n+1)=q from
      (List.cons.inj z).1)
  induction r generalizing x j with
  | zero =>
    cases j with
    | zero =>
      change At x (n+1) (marker b) at h
      cases b <;> exact peek h (q:=hot) rfl
    | succ j =>
      have g := (At.take (a:=pulse) (b:=train pulse (marker b) j) h).1
      exact peek g (q:=warm) rfl
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      have g := (At.take (a:=pulse) (b:=train pulse (marker b) j) h).2
      rw [show pulse.length=15 by rfl] at g
      rw [show 15*(r+1)+5=15+(15*r+5) by omega,passes_add,ih g (by omega)]
      simp

def probe (x : Tape) (n t : Nat) :=
  Rule30.run (shift (row x) n) t (↑t-173)

theorem atCut (x : Tape) (n t : Nat) : probe x n t=steps x t (n+173) := by
  rw [probe,shifted,←run_eq]
  simp only [atTime,Cascade.frame,Int.zero_add]
  congr 1
  omega

theorem frontRead (h : Pair (steps x 122) (n+174) (Turn.lead false) (marker b) i j)
    (l : r≤i) : probe x n (122+15*r)=(r != i) := by
  rw [atCut,steps_add,←run_eq]
  exact forward_sample (AndWave.exactFront h.forward) l

theorem rearRead (h : Pair (steps x 122) (n+174) (Turn.lead false) (marker b) i j)
    (l : r≤j) (u : n+174≤d) (v : 15*r+5≤d) :
    probe x n (122+date d (15*r+5))=(r==j) := by
  rw [atCut,steps_add,←run_eq,observe _ _ _ _ v (by omega)]
  exact rearBit h.backward l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
