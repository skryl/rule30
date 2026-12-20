import Rule30.LampStopQuintBinaryCards

/-!
The first inverse card has exactly one independent command site. With
the same tail on the two sides, all more western cells agree. The
other six cards already have a common input by Binary.next.
-/
namespace Rule30.LampStop.Quint.Binary
open Borrow.Toggle (Word)
open HiddenTile.Restart (rewind ladder under)
open HiddenTile.Birch (sameRewind)
open Bridge (edge raw endAt)
set_option Elab.async false
set_option maxHeartbeats 5000000

def close (a c d : Word) :=
  ((List.range 14).all fun i =>
    decide (i=0) || rewind a.clock 0 10 (raw c) i == rewind a.clock 0 10 (raw d) i) &&
  (List.range 10).all fun i => endAt a c i == endAt a d i

variable {a c d : Word} {j : Int} {x y : Row} {v w : Nat → Bool}

private theorem rest (good : close a c d=true) (f : ∀i,i<14 → v i=raw c i)
    (g : ∀i,i<14 → w i=raw d i) (s : ∀i,14≤i → v i=w i) (r m : Nat) (l : r+m=10) :
    ∀i,14≤i → rewind a.clock r m v i=rewind a.clock r m w i := by
  induction m generalizing r with
  | zero => exact s
  | succ m ih =>
    have e := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2
      r (List.mem_range.mpr (by omega)))
    intro i z
    rw [rewind,rewind]
    apply congrArg Prod.fst
    apply Bridge.extend _ (ih (r+1) (by omega)) i z
    rw [Bridge.boundary f _ _ (by omega),Bridge.boundary g _ _ (by omega),e]

private theorem front (h : HiddenTile.Strip x (j-4-13) 14 c.bits) (i : Nat) (l : i<14) :
    plant j a x (j-14-↑i)=rewind a.clock 0 10 (raw c) i := by
  rw [plant,if_pos (by omega),under,show (j-3-↑(10:Nat)-(j-14-↑i)-1:Int).toNat=i by omega,
    sameRewind (u:=fun k : Nat => x (j-3-↑k-1)) (v:=raw c) a.clock 0 10 i
      (fun k _ => Bridge.matchesRaw (j:=j) h k (by omega))]

theorem shared (good : close a c d=true)
    (h : HiddenTile.Strip x (j-4-13) 14 c.bits)
    (k : HiddenTile.Strip y (j-4-13) 14 d.bits)
    (s : ∀i,i<j-4-13 → x i=y i) (i : Int) (l : i<j-14) :
    plant j a x i=plant j a y i := by
  by_cases z : (j-14-i).toNat<14
  · have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 _ (List.mem_range.mpr z)
    rw [decide_eq_false (show (j-14-i).toNat≠0 by omega),Bool.false_or,beq_iff_eq,
      ←front (a:=a) h _ z,←front (a:=a) k _ z,show j-14-↑(j-14-i).toNat=i by omega] at r
    exact r
  rw [plant,plant,if_pos (by omega),if_pos (by omega),under,under,
    rest good (Bridge.matchesRaw h) (Bridge.matchesRaw k) (fun r u => s _ (by omega))
      0 10 rfl _ (by omega)]

theorem contact (b : Bool) (h : HiddenTile.Strip x (j-4-13) 14 (word 6 b 0).bits) :
    plant j (head 0) x (j-14)=b := by
  have z := front (a:=head 0) h 0 (by decide)
  rw [Int.natCast_zero,Int.sub_zero] at z
  exact z.trans (by cases b <;> decide +kernel)

theorem changes (b r : Bool) : close (head 0) (word 6 b 0) (word 6 r 0)=true := by
  cases b <;> cases r <;> decide +kernel

end Rule30.LampStop.Quint.Binary
