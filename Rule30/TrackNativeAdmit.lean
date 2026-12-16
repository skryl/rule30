import Rule30.TrackNativeTrial

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

def Admitted (u : Word) (a : Nat) := 0<a ∧ 2^(3*u.length)∣a

variable {u : Word} {a j : Nat}

theorem eligible (w : 0<a) : 2^j∣a ↔ j≤level a := by
  rw [←below _ _ w,index]
  rcases Nat.lt_trichotomy j (level a) with h|h|h
  · have := TrackBeacon.clock.decreasing h;omega
  · rw [h];simp
  have := TrackBeacon.clock.decreasing h;omega

theorem admitted (e : Admitted u a) : 3*u.length≤level a :=
  (eligible e.1).mp e.2

theorem large (h : u≠[]) (g : 3*u.length≤j) : 2*pad u≤depth u j := by
  have w : u.length>0 := List.length_pos_iff.mpr h
  have := deep u j (by omega)
  unfold pad;omega

/-- The position of the translated west endpoint is the only
bit inspected at launch. Subsequent observations are pairs. -/
def delay (d : Nat) := (d+1)/2
def raw (u : Word) (a d : Nat) :=
  run (input u) (a+delay d) (boundary u a-↑d+↑(delay d))

theorem pair (u : Word) (a m : Nat) :
    let x := boundary u a-↑(m+1:Nat)
    raw u a (2*m+1)=run (input u) (a+(m+1)) (x+1) ∧
    raw u a (2*m+2)=run (input u) (a+(m+1)) x := by
  dsimp only
  rw [raw,raw,show delay (2*m+1)=m+1 by unfold delay;omega,
    show delay (2*m+2)=m+1 by unfold delay;omega]
  constructor <;> congr 1 <;> omega

theorem high (u : Word) (d : Nat) :
    run (input u) (delay d) (-(pad u:Int)-↑d+↑(delay d))=true := by
  cases v : delay d with
  | zero =>
    have : d=0 := by unfold delay at v;omega
    simp only [this,Int.natCast_zero,Int.sub_zero,Int.add_zero,run]
    exact (bound u).1
  | succ m =>
    rcases show d=2*m+1 ∨ d=2*m+2 by unfold delay at v;omega with l|l
    · rw [show -(pad u:Int)-↑d+↑(m+1:Nat)= -(pad u:Int)-↑m by omega,
        run,step,(left u m).2 _ (by omega),(left u m).1,localRule,Bool.true_or];rfl
    rw [show -(pad u:Int)-↑d+↑(m+1:Nat)= -(pad u:Int)-↑(m+1:Nat) by omega,
      (left u _).1]

end Rule30.TrackNative
