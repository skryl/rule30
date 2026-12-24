import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseSchedule

/-! Exact rightward flights when the destination ray is even.
All four assignments share one mask and flight distance. For
each old value both physical inputs use the same dates. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
open Carrier (ray)
open Trio (bit)
open Rail (Pair Contact)

def gain (n t d : Nat) := bit (input false) 30 (visit n t-d)

def date (n t : Nat) (r : Bool) (k : Nat) := select n t r+2*span n*k

private theorem offset (n t : Nat) (r : Bool) (k : Nat) :
    ∃m : Nat,date n t r k=visit n t+span n*m := by
  rw [date,select,Nat.mul_comm 2,Nat.mul_assoc]
  split
  · exact ⟨2*k,rfl⟩
  exact ⟨2*k+1,by rw [Nat.mul_succ];omega⟩

variable {n t d : Nat}

theorem ahead (l : 0<n) (g : position n=30+2*d+2) (r : Bool) (k : Nat) :
    max (thresholdAt n) t≤date n t r k-d ∧ date n t r k-d+d=date n t r k := by
  have b := (selected l t r).1
  unfold start at b
  unfold date
  omega

theorem launch (l : 0<n) (g : position n=30+2*d+2) (r q : Bool) (k : Nat) :
    bit (input q) 30 (date n t r k-d)=(q ^^ gain n t d) := by
  have p := paired false l
  have b := (chosen l t).1
  unfold start at b
  have z : thresholdAt n≤visit n t-d := by omega
  have e : Clock.Returns (input false) 30 (visit n t-d) (span n) := Rail.leftAt p z
  have f : bit (input false) 30 (date n t r k-d)=gain n t d := by
    obtain ⟨m,c⟩ := offset n t r k
    rw [c,show visit n t+span n*m-d=visit n t-d+span n*m by omega]
    exact e.times m _ (Int.le_refl _)
  cases q with
  | false => rw [Bool.false_xor,f]
  | true =>
    have y : thresholdAt n≤date n t r k-d :=
      Nat.le_trans (Nat.le_max_left _ _) (ahead l g r k).1
    have a := (p.left _ y).flip
    rw [shift] at a
    rw [←f,bit,bit,a,Bool.true_xor]

theorem flight (l : 0<n) (g : position n=30+2*d+2) (t : Nat) (r q : Bool) (k : Nat) :
    let u := date n t r k-d
    t≤u ∧ u+d=date n t r k ∧
      Contact (input q) 30 (position n) u d (q ^^ gain n t d) r
        (gain n t d ^^ control n t) := by
  obtain ⟨a,b⟩ := ahead (t:=t) l g r k
  have v := permanent l t r k q
  refine ⟨Nat.le_trans (Nat.le_max_right _ _) a,b,Rail.realize (paired q l)
    (Nat.le_trans (Nat.le_max_left _ _) a) g ⟨launch l g r q k,?_⟩⟩
  dsimp only
  rw [b,←Bool.xor_assoc, Bool.xor_assoc q,
    Bool.xor_self,Bool.xor_false]
  exact ⟨v.1,v.2.2.1⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
