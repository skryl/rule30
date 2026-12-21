import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffWheel

/-!
Arithmetic of the calibration. The last usable position in
the relevant residue class suffices. Every selected terminal
state has exactly the same 29-bit behavior as the corresponding
inverse preparation for an arbitrary common age.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

namespace Duplex
open Wheel

def ready (j : Nat) :=
  calibrated (turn (home false) j) (turn (home true) j)=true

def Recent (j d : Nat) :=
  j<3*d ∨ ∃p≤d,3*p≤j ∧ ready (j-3*p)

theorem latest (j : Nat) : Recent j (Wheel.start.walk j).age := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [Wheel.age]
    split
    next h =>
      rw [(spinAt Wheel.start j).1,(spinAt Wheel.start j).2] at h
      exact .inr ⟨0,by decide,by omega,h⟩
    by_cases q : j<3
    · exact .inl (by omega)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤j by omega)
    rw [Nat.add_comm 3 i,show (Wheel.start.walk (i+3)).lag=(Wheel.start.walk i).age by rfl]
    rcases ih i (by omega) with e|⟨p,l,u,v⟩
    · exact .inl (by omega)
    refine .inr ⟨p+1,by omega,by omega,?_⟩
    rw [show i+3-3*(p+1)=i-3*p by omega]
    exact v

theorem repeats {u : Nat} (h : turn u 4096=u) (k : Nat) : turn u (4096*k)=u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,turn_add,ih,h]

/-- Pick a good load at most 53 three-pulse spacers away. -/
theorem align {z : Wheel} (h : Batch Wheel.start 4255 z) (n : Nat) :
    ∃p≤53,∃m,ready m ∧ (m+(n+3*p))%4096=0 := by
  let j := 4254-(n+158)%4096
  have l : 159≤j := by unfold j;omega
  have a : j<4255 := by unfold j;omega
  have b := h.close j a
  rcases latest j with u|⟨p,e,v,r⟩
  · omega
  refine ⟨p,by omega,j-3*p,r,?_⟩
  unfold j at *
  omega

theorem inverse {u v : Nat} (q : turn u 4096=u)
    (h : (m+(n+3*j+(k+1)))%4096=0)
    (e : turn v (k+1)=u) :
    Alike (reserve (n+3*j) v.testBit) (turn u m).testBit := by
  have b := repeats q ((m+(n+3*j+(k+1)))/4096)
  rw [show 4096*((m+(n+3*j+(k+1)))/4096)=m+(n+3*j+(k+1)) by omega,
    turn_add,turn_add] at b
  apply undo (u:=stack (n+3*j))
  rw [reserve,Repeat.packed]
  apply undo (u:=stack (k+1))
  have c := turn_ok (u:=v) (x:=v.testBit) (fun _ _ => rfl) (k+1)
  have f := turn_ok (u:=turn u m) (x:=(turn u m).testBit) (fun _ _ => rfl) (n+3*j)
  have g := turn_ok f (k+1)
  rw [b] at g
  rw [e] at c
  exact fun i l => (c i l).trans (g i l).symm

end Duplex

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
