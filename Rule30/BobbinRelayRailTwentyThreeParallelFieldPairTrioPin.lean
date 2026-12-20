import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioSense
import Rule30.BobbinRelayRailTwinBoundary

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The pin theorem is independent of the temporal marker or
counter value. A cone comparison transfers the checked pin
at the reference machine to any 34-ray junction.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

variable {r : Tape} {c d : Bool}

def reference (b : Bool) := Machine.Fixed.supply 0 false (Write.load (!b) empty)

theorem initial (b : Bool) : Running (reference b) 16 0 false ∧
    drop (reference b) 16=Write.load (!b) empty :=
  Machine.Fixed.start 0 false _

theorem window (h : drop x n=Write.load (!b) s) :
    Window x n 34 (Write.code (!b)).testBit := (Stage.unpack h).1

theorem projected (h : drop x n=Write.load (!b) s) (l : 16≤i) (u : i<34) :
    steps x 8 (n+i)=steps (reference b) 8 (16+i) := by
  rw [Boundary.cone (window h) _ _ l u,Boundary.cone (window (initial b).2) _ _ l u]

theorem pin (h : drop x n=Write.load (!b) s) : steps x 8 (n+17)=b := by
  rw [projected h (by decide : 16≤17) (by decide),Write.pin (initial b).1 (initial b).2,
    Bool.not_not]

theorem one (hn : 2≤n) (h : drop x n=Write.load (!b) s)
    (a : ∀j<n,x j=r j) (t : drop r n=Write.load (!d) s) :
    steps r 8=RingScan.replace (steps x 8) (n+17) d := by
  have q := Write.pair (x:=reference b) (y:=reference d) (n:=16)
    (by decide) (initial b).1 (fun j l => (if_pos l).trans (if_pos l).symm)
    (initial b).2 (initial d).2
  have same : ∀j<n+16,x j=r j := by
    have z : ∀b d : Bool,∀j : Fin 16,(Write.code (!b)).testBit j.val=
        (Write.code (!d)).testBit j.val := by decide +kernel
    intro j l
    by_cases u : j<n
    · exact a j u
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
    rw [window h _ (by omega),window t _ (by omega)]
    exact z b d ⟨_,by omega⟩
  funext i
  by_cases e : i=n+17
  · rw [e,RingScan.replace,if_pos rfl,pin t]
  rw [RingScan.replace,if_neg e]
  by_cases l : i<n+16
  · exact (Machine.Fixed.tickSame same 8 i l).symm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤i)
  by_cases u : i<34
  · rw [projected h (by omega) u,projected t (by omega) u,q,RingScan.replace,if_neg (by omega)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 34≤i)
  rw [←Nat.add_assoc]
  exact congrFun ((Write.out hn t).trans (Write.out hn h).symm) i

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
