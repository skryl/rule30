import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCrossContact

/-! Any later instantaneous sample of the taps determines the
entire initial word. The same finite inverse can initialize a
requested word at any specified time after the loading step. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
open Carrier (ray)
open Relay (record)
open Projection (correction)

def decode (t u : Nat) (v : Nat → Bool) : Nat → Nat → Bool
  | 0 => v
  | k+1 =>
    let w := decode t u v k
    set w k (v k ^^ correction t k w u)

theorem unchanged (t u : Nat) (v : Nat → Bool) {m k : Nat} (h : k≤m)
    (i : Nat) (l : i<k) : decode t u v m i=decode t u v k i := by
  induction h with
  | refl => rfl
  | step h ih =>
    rw [decode,set,if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le l h))]
    exact ih

theorem inverse (t u : Nat) (v : Nat → Bool) {i m : Nat} (l : i<m) :
    decode t u v m i=(v i ^^ correction t i (decode t u v m) u) := by
  have h := unchanged t u v (k:=i+1) (m:=m) l i (Nat.lt_succ_self _)
  have f : correction t i (decode t u v m) u=correction t i (decode t u v i) u :=
    Projection.depends (unchanged _ _ _ (Nat.le_of_lt l))
  rw [h,decode,set,if_pos rfl,f]

theorem recover {x : Row} {t m : Nat} {w : Nat → Bool} {q : Bool}
    (a : installed x t m w q) (u i : Nat) (l : i≤m) :
    decode t u (record x (t+u)) (m+1) i=record x t i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have f : ∀k : Nat,k<i → decode t u (record x (t+u)) (m+1) k=w k := by
      intro k b
      exact (ih k b (by omega)).trans (Bank.lower a k (by omega))
    rw [inverse _ _ _ (by omega),Projection.depends f,record,Projection.simultaneous a l,
      Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    rfl

theorem program {x : Row} {t m : Nat} (v : Nat → Bool) (u : Nat)
    (a : installed x t m (decode t u v (m+1)) (decode t u v (m+1) m)) (i : Nat) (l : i≤m) :
    record x (t+u) i=v i := by
  have f : ray x t (tap i)=decode t u v (m+1) i := by
    rcases Nat.eq_or_lt_of_le l with rfl|h
    · exact a.2.1
    exact Bank.lower a i h
  rw [record,Projection.simultaneous a l,f,inverse _ _ _ (by omega),Bool.xor_assoc,
    Bool.xor_self,Bool.xor_false]

theorem requested (d m u : Nat) (v : Nat → Bool) :
    let t := (Deep.path Deep.origin d).time
    let w := decode t u v (m+1)
    let x := deepRow d m w (w m)
    ∀i : Nat,i≤m → record x (t+u) i=v i :=
  program v u (recovered d m _ _)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
