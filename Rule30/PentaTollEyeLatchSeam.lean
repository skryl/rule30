import Rule30.PentaTollEyeLatchSeal
import Rule30.PentaTollEyeLatchDouble
import Rule30.PentaTollEyeInput

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

open Rule30.Packet (evolve)
open Rule30.Diagonal.Packets.Spatial (cone)

theorem commonBits {a b c d n t : Nat} (g : seals n a b c d=true)
    (l : t<n) (i : Nat) (h : i<2) :
    (evolve a t).testBit i = (evolve b t).testBit i := by
  induction t generalizing n a b with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [seals,Bool.and_eq_true,beq_iff_eq] at g
      have p : (3:Nat).testBit i=true := by
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
      have e := congrArg (fun z => Nat.testBit z i) g.1
      simpa only [evolve,Nat.testBit_and,p,Bool.and_true] using e
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [seals,Bool.and_eq_true] at g
      rw [evolve,evolve]
      exact ih g.2 (by omega)

def fixed (x : Row) (t i : Nat) := run x t (-139074+↑i+↑t)

theorem before (q b : Bool) (t i : Nat) (e : t<69537) (f : i<2) :
    fixed (board false false) t i=fixed (board q b) t i := by
  apply cone (i:= -139074+↑i) (j:= -139074+↑i)
  intro k l
  exact common _ _ _ _ _ (Or.inl (by omega))

theorem secondHalf (q b : Bool) (t i : Nat) (e : t<69537) (f : i<2) :
    fixed (board q b) (69537+t) i=((evolve (test q b).half t).testBit i) := by
  have a : Packet.Has (run (board q b) 69537) (-69537) 139082 (test q b).half :=
    (actual q b).half
  have s := a.after (m:=2) t (by omega) i f
  rw [fixed,run_add, s]
  congr 1;omega

def Locked (q b : Bool) := ∀t<139074,∀i<2,
  fixed (board false false) t i=fixed (board q b) t i

theorem lock (q b : Bool) (h : ∃a b',seals 69537 half0 (test q b).half a b'=true) :
    Locked q b := by
  intro t l i f
  by_cases a : t<69537
  · exact before q b t i a f
  obtain ⟨k,rfl⟩ : ∃k,t=69537+k := ⟨t-69537,by omega⟩
  have p : k<69537 := by omega
  rw [secondHalf _ _ k i p f,secondHalf _ _ k i p f]
  obtain ⟨_,_,g⟩ := h
  exact commonBits g p i f

end Rule30.Penta.Toll.EyeLatch
