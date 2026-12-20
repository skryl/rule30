import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeWaves
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFive

/-!
A finite string of passive records filters arbitrary inverse carry
histories. One record per tick suffices. The action on *any* following
tape is the canonical sequence of phases, even if the input carries
and record widths vary independently.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Five
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

theorem beyond (u : Trace) (s : Tape) (n : Nat) :
    ∃v : Trace, v.length=u.length ∧
      drop (Repeat.unscan u s) n=Repeat.unscan v (drop s n) := by
  induction u generalizing s with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p u ih =>
    obtain ⟨v,l,h⟩ := ih (send p s)
    refine ⟨Shadow.Control.carry p s n :: v,by simp [l],?_⟩
    rw [Repeat.unscan,h,Wake.shift,Repeat.unscan]

def phases (i : Nat) : Nat → Trace
  | 0 => []
  | n+1 => Wake.phase i :: phases (i+1) n

theorem washField (u : Trace) (s : Tape) (w : List Bool) (i : Nat) (l : u.length≤w.length) :
    drop (Repeat.unscan u (Wake.field i w s)) (width w)=Repeat.unscan (phases i u.length) s := by
  induction w generalizing u s i with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero (show u.length=0 by simpa using l)
    subst u
    exact Wake.tail [] _ _
  | cons b w ih =>
    cases u with
    | nil => exact Wake.tail _ _ _
    | cons p u =>
      rw [Repeat.unscan,width,Rec.split,Wake.field]
      obtain ⟨v,d,r⟩ := beyond u (send p (Rec.concat (Wake.value i b).testBit
        (extent b) (Wake.field i w s))) (extent b)
      rw [r,Wake.step,Wake.slide,ih v (send (Wake.phase i) s) (i+1)
        (by simp only [List.length_cons] at l;omega),d,List.length_cons,phases,Repeat.unscan]

theorem phases_repeat (i n : Nat) : phases (i+12) n=phases i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e : Wake.phase (i+12)=Wake.phase i := by simp [Wake.phase,Ripple.wheel]
    rw [phases,phases,e,show i+12+1=i+1+12 by omega,ih]

theorem phases_prefix (i n t : Nat) :
    phases i (n+t)=phases i n ++ phases (i+n) t := by
  induction n generalizing i with
  | zero => simp [phases]
  | succ n ih =>
    rw [Nat.succ_add,phases,phases,List.cons_append,ih,show i+1+n=i+(n+1) by omega]

theorem standard (k : Nat) : phases 0 (12*k)=stack k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,phases_prefix,phases_repeat,ih]
    rfl

theorem washAny (u : Trace) (s : Tape) (w : List Bool) (k : Nat)
    (l : u.length=12*k) (r : u.length≤w.length) :
    drop (Repeat.unscan u (prefixTape w s)) (width w)=Repeat.unscan (stack k) s := by
  rw [←Wake.rawField,washField u s w 0 r,l,standard]

theorem wash (u : Trace) (s : Tape) (n k : Nat) (l : u.length=12*k) (r : u.length≤n) :
    drop (Repeat.unscan u (prefixTape (List.replicate n false) s)) (14*n)=
      Repeat.unscan (stack k) s := by
  have eq (m : Nat) : width (List.replicate m false)=14*m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,width,ih,show extent false=14 by rfl,Nat.mul_succ,Nat.add_comm]
  rw [←eq,washAny u s _ k l (by simpa using r)]

end Field.Pair.Five
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
