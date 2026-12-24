import Rule30.CouplerStripeSelectBankDispatchModel

/-! A bounded search for the next genuine emission. Its
stopping time is independent of the previous contents of this tap. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)

attribute [local irreducible] Carrier.ray predict

def seek (s i : Nat) (w : Word) : Nat → Nat → Nat
  | u,0 => u+1
  | u,k+1 => if predict s i w u then u+1 else seek s i w (u+1) k

def next (s i : Nat) (w : Word) (u : Nat) := seek s i w u (interval i+1)

variable {x : Row} {s i u k : Nat} {w z : Word} {q : Bool}

theorem seekSame (e : ∀j,j<i → w j=z j) (s u k : Nat) :
    seek s i w u k=seek s i z u k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [seek,seek,depends e,ih]

theorem nextSame (e : ∀j,j<i → w j=z j) (s u : Nat) :
    next s i w u=next s i z u := seekSame e _ _ _

theorem search (h : installed x s i w q) (l : interval i≤u)
    (a : ∃v,s+u<v ∧ v≤s+u+k ∧ Cascade.Stamp x (tap i) v) :
    Cascade.First x (tap i) (s+u) (s+seek s i w u k) := by
  induction k generalizing u with
  | zero => obtain ⟨_,_,_,_⟩ := a;omega
  | succ k ih =>
    rw [seek]
    split
    · rename_i g
      exact ⟨by omega,(mark h l).mpr g,fun _ e _ => by omega⟩
    rename_i e
    have f : ¬Cascade.Stamp x (tap i) (s+(u+1)) := fun p => e ((mark h l).mp p)
    obtain ⟨v,b,c,d⟩ := a
    have z : s+(u+1)≠v := fun y => f (y.symm ▸ d)
    have j := ih (u:=u+1) (by omega) ⟨v,by omega,by omega,d⟩
    refine ⟨Nat.lt_trans (by omega) j.1,j.2.1,fun t b' d' => ?_⟩
    have z' : s+(u+1)≠t := fun y => f (y.symm ▸ d')
    exact j.2.2 _ (by omega) d'

theorem first (h : installed x s i w q) (l : interval i≤u) :
    Cascade.First x (tap i) (s+u) (s+next s i w u) := by
  have g : Quartet.Source x s (tap i) (interval i) := (Quartet.installedEngine h).source
  have e : interval i%2=0 := by have a := Cascade.fourth i;omega
  obtain ⟨v,a,b,c⟩ := found g (t:=s+u) (by omega) e
  exact search h l ⟨v,a,by omega,(Cascade.actual g (by omega)).mpr c⟩

end Rule30.WriteChain.Select.Bank.Dispatch
