import Rule30.CouplerStripeSelectBankEvent
import Rule30.CouplerStripeSelectBankResult

/-! A finite window of timed writes determines every earlier
loaded bit and the computed result. Its length depends only on
the rank being read. The two physical tap addresses may differ. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Quartet.Signal (Prefix)

def agree (x y : Row) (j k : Int) (s t u P : Nat) :=
  ∀v,u≤v → v<u+2*P+2 → event x j (s+v)=event y k (t+v)

variable {x y : Row} {j k : Int} {s t u P a c : Nat}

theorem trace (h : Source x a j P) (g : Source y c k P)
    (l : a≤s+u) (r : c≤t+u) (p : P%2=0) (z : 0<P) (e : agree x y j k s t u P) :
    ∃d,Prefix x y s t j k d := by
  obtain ⟨v,b,f,m⟩ := found h l p
  let d := v-s
  have low : u<d := by unfold d;omega
  have high : d≤u+P+1 := by unfold d;omega
  have atD : flag x j (s+d) := by rwa [show s+d=v by unfold d;omega]
  have q (w : Nat) (b : w<P) :
      address x j (s+(d+w))=address y k (t+(d+w)) := by
    induction w with
    | zero =>
      rw [Nat.add_zero]
      exact restart h g (by omega) (by omega) atD (e d (by omega) (by omega))
    | succ w ih =>
      have p := e (d+w+1) (by omega) (by omega)
      have q := e (d+w+2) (by omega) (by omega)
      rw [←Nat.add_assoc s (d+w),←Nat.add_assoc t (d+w)] at p q
      rw [←Nat.add_assoc d w,←Nat.add_assoc,←Nat.add_assoc t,
        reconstruct h (by omega),reconstruct g (by omega),p,q,ih (by omega)]
  refine ⟨d,?_,fun w b => (h.zero _ (by omega)).trans (g.zero _ (by omega)).symm⟩
  intro w b
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases m : w<d+P
    · have a := q (w-d) (by omega)
      rw [show d+(w-d)=w by omega] at a
      exact a
    have i := ih (w-P) (by omega) (by omega)
    rw [show s+w=s+(w-P)+P by omega,show t+w=t+(w-P)+P by omega,
      h.flips _ (by omega),g.flips _ (by omega),i]

open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap dest fromTime)

theorem identify {n m : Nat} {w v : Nat → Bool} {q b : Bool}
    (h : installed x s n w q) (g : installed y t n v b) (d : n≤m)
    (l : fromTime x s m+interval m+1≤s+u)
    (r : fromTime y t m+interval m+1≤t+u)
    (e : agree x y (dest x s m) (dest y t m) s t u (interval m)) :
    dest x s m=dest y t m ∧ Quartet.Same n w v q b := by
  obtain ⟨_,f⟩ := trace (Quartet.newEngine h m).source (Quartet.newEngine g m).source
    l r (by unfold Strip.Head.Train.Compare.Order.Bridge.Bank.span;omega)
    (Strip.Head.Train.Compare.Order.Bridge.Bank.lapse m) e
  have a := f.unique h g (by have v := Quartet.Signal.eastern h d;omega)
    (by have v := Quartet.Signal.eastern g d;omega)
  exact ⟨Int.ofNat_inj.mp a.1,a.2⟩

theorem initialRead (xs ys : List Gate.Op) (n : Nat) (w v : Nat → Bool)
    (b c : Bool) (u : Nat)
    (e : agree (seed xs n w b) (seed ys n v c) (tap n) (tap n)
      (date xs n) (date ys n) u (interval n)) :
    Gate.follow xs b=Gate.follow ys c ∧ ∀i,i<n → w i=v i := by
  have h := loaded xs n w b
  have g := loaded ys n v c
  obtain ⟨_,f⟩ := trace (Quartet.installedEngine h).source (Quartet.installedEngine g).source
    (Nat.le_add_right _ u) (Nat.le_add_right _ u)
    (by unfold Strip.Head.Train.Compare.Order.Bridge.Bank.span;omega)
    (Strip.Head.Train.Compare.Order.Bridge.Bank.lapse n) e
  exact (f.unique h g (Int.le_refl _) (Int.le_refl _)).2

end Rule30.WriteChain.Select.Bank
