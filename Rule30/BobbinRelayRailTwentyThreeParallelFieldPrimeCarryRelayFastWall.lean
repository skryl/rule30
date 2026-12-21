import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFastWash
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFastPanel

/-!
An arbitrary inverse history of k periods passes through 60k+56 rays and leaves a clean preload of 4k+3 periods. The installer is independent of the initial suffix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Shield.Fast
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Pair Pair.Prime
open Pair.Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {u v : Trace} {b d : Bool}

open Pair.Trio.Logic Store Flow

theorem single (u : Trace) (s : Tape) (m : Nat) :
    walk u (place 1 s) (20+m)=walk (sweep u) s m := by
  have f : Prefix (place 1) 20 := fixed _ _
  rw [Half.Wiring.splitWalk f]
  have h : walk u (place 1 empty) 20=sweep u := by
    exact Profile.cover (x:=place 1 empty) (y:=(raw true).testBit) (fun _ l => if_pos l) _
  rw [h]

theorem advance (k : Nat) (u : Trace) (s : Tape) :
    walk u (road k s) (60*k+56)=walk (rinse k u) (Machine.Fixed.preload 1 s) 56 := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [show 60*(k+1)+56=20+(20+(20+(60*k+56))) by omega,road,
      single,single,single,ih,rinse]
    rfl

theorem silent (s : Tape) (k : Nat) :
    walk (stack k) (Machine.Fixed.preload 1 s) 56=stack k := by
  have g := Shield.advance (stack k) s 1
  rw [Nat.mul_one] at g
  rw [g]
  clear g
  induction k with
  | zero => rfl
  | succ k ih =>
    change Shield.clean _ (history++stack k)=history++stack k
    rw [Shield.units,ih]

def wall (u : Trace) (k : Nat) :=
  Aligned.preimage (road k) (60*k+56) u

theorem wallSize (u : Trace) (k : Nat) : Prefix (wall u k) (60*k+56) :=
  Aligned.fixedInverse (width _) _

theorem isolate (h : u.length=12*k) (s : Tape) :
    Repeat.unscan u (barrier k s)=wall u k (reserve (4*k+3) s) := by
  rw [barrier,Aligned.stageInverse _ (60*k+56),advance,clean _ h,silent,reserve,reserve,
    Aligned.consecutive]
  rw [stack,stack,←append_train,show 3*k+3+k=4*k+3 by omega]
  rfl

variable {f : Tape → Tape} {w d : Nat}

theorem separate (h : Frame f w d) (a : d+u.length=12*k) :
    ∃p : Tape → Tape, Prefix p (w+(60*k+56)) ∧
      ∀s,Repeat.unscan u (f (barrier k s))=p (reserve (4*k+3) s) := by
  obtain ⟨p,v,b,l,q⟩ := h u
  exact ⟨_,b.thenDo (wallSize v k),fun s => by rw [q,isolate (l.trans a)]⟩

theorem install (h : Frame f w (12*d)) (j : Nat) :
    ∃p : Tape → Tape, Prefix p (w+(60*(d+j)+56)) ∧
      ∀s,reserve j (f (barrier (d+j) s))=p (reserve (4*(d+j)+3) s) :=
  separate h (u:=stack j) (by rw [stack,train_size,Nat.mul_add])

end Field.Shield.Fast
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
