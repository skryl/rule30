import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcFlight

/-! A common transfer schedule with an actual intervening memory
write. The first two senders are always 30 and 118. Each target
operation repeats with the opposite old target. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (Agree ray)
open Rail (Pair Contact)
open Trio (bit)

def depart (n t k : Nat) := pick n t (length n)+span n*k

structure Relay (n t b u : Nat) : Prop where
  time : t+43≤b
  hold : Held (input false) 118 4 b u
  first : ∀q : Bool,Contact (input q) 30 118 (b-43) 43 (q ^^ initial b) (old b)
    (initial b ^^ drive b)
  same : ∀r : Nat,b<r → r<u → source (input false) r 118=source (input true) r 118
  second : ∀q : Bool,Delivery q (position n) u (length n)
  read : ∀q : Bool,bit (input q) 118 u=(bit (input q) 118 (b+1) ^^ carry b u)
  use : ∀q : Bool,source (input q) (u+length n) (position n)=
    (bit (input q) 118 (b+1) ^^ carry b u ^^ sign (position n) u (length n))

variable {n u : Nat}

theorem again (l : 1<n) (a : thresholdAt n≤u)
    (g : signal (input false) 118 (position n) 4 (length n) u) :
    signal (input false) 118 (position n) 4 (length n) (u+span n) := by
  have p := mid false l
  refine ⟨?_,?_⟩
  · rw [gap,bit,bit,show u+span n+4=u+4+span n by omega,
      Rail.leftAt p a _ (Int.le_refl _),
      Rail.leftAt p (show thresholdAt n≤u+4 by omega) _ (Int.le_refl _)]
    exact g.1
  rw [source,source,show u+span n+length n=u+length n+span n by omega,
    show u+length n+span n+4=u+length n+4+span n by omega,
    (p.right (u+length n) (by omega)).lower _ (by omega),
    (p.right (u+length n+4) (by omega)).lower _ (by omega)]
  exact g.2

theorem activeAt (l : 1<n) (t k : Nat) :
    let u := depart n t k
    ready n t≤u ∧ signal (input false) 118 (position n) 4 (length n) u := by
  obtain ⟨r,_,g⟩ := selected l t (length n)
  induction k with
  | zero => simpa only [depart,Nat.mul_zero,Nat.add_zero] using And.intro r g
  | succ k ih =>
    obtain ⟨c,z⟩ := ih
    rw [depart,Nat.mul_succ,←Nat.add_assoc]
    exact ⟨Nat.le_trans c (Nat.le_add_right _ _),again l
      (by unfold ready depart at c;omega) z⟩

theorem series (l : 1<n) (t k : Nat) :
    ∃b : Nat,Relay n t b (depart n t k) := by
  obtain ⟨r,g⟩ := activeAt l t k
  unfold ready at r
  obtain ⟨b,_,e⟩ := store (mid false l) (by omega) g
  have z := e.recent
  refine ⟨b,by omega,e,fun q => (first l (by omega) e q).2,action e,
    delivery l (by omega) g,retainedValue e,?_⟩
  intro q
  rw [wire g q,retainedValue e q]

theorem alternating (l : 1<n) (t k : Nat) (q : Bool) :
    let u := depart n t k+length n
    let v := depart n t (k+1)+length n
    source (input q) v (position n)=source (input q) u (position n) ∧
    bit (input q) (position n) v=(!bit (input q) (position n) u) := by
  have z := (activeAt l t k).1
  unfold ready at z
  have c := (mid q l).right (depart n t k+length n) (by omega)
  have e : depart n t (k+1)+length n=depart n t k+length n+span n := by
    rw [depart,depart,Nat.mul_succ];omega
  dsimp only
  rw [e]
  exact ⟨c.lower _ (by omega),c.flip⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
