import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailPair

/-! A later protected site distinguishes two phases of an earlier
rank in its update decision. Once in every half-period of the target
it must do so with equal old target values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
open Carrier (ray)
open Rail (Pair)
open Trio (bit)

def gap (x : Row) (j p u : Nat) := bit x j u ^^ bit x j (u+p)

def rising (x : Row) (j p u : Nat) :=
  gap x j p u=false ∧ gap x j p (u+1)=true

private theorem boundary (b : Nat → Bool) {u v : Nat} (l : u≤v)
    (a : b u=false) (f : b v=true) :
    ∃t : Nat,u≤t ∧ t<v ∧ b t=false ∧ b (t+1)=true := by
  induction l with
  | refl => rw [a] at f;contradiction
  | step l ih =>
    rename_i v
    cases h : b v with
    | false => exact ⟨v,l,by omega,h,f⟩
    | true =>
      obtain ⟨t,r,z,c,d⟩ := ih h
      exact ⟨t,r,by omega,c,d⟩

variable {x : Row} {s i j p h u : Nat}

theorem repeats (a : Pair x s i j p h) (l : s≤u) :
    gap x j p (u+h)=gap x j p u := by
  rw [gap,gap,bit,bit,show u+h+p=u+p+h by omega,(a.right _ l).flip,
    (a.right (u+p) (by omega)).flip]
  exact (show ∀b c : Bool,(!b ^^ !c)=(b ^^ c) by decide) _ _

theorem changes (a : Pair x s i j p h) (l : s≤u) :
    gap x j p (u+1)=(gap x j p u ^^ (source x u j ^^ source x (u+p) j)) := by
  rw [gap,gap,bit,bit,show u+1+p=u+p+1 by omega,(a.right _ l).write,
    (a.right (u+p) (by omega)).write]
  exact (show ∀b c v w : Bool,(b ^^ v ^^ (c ^^ w))=(b ^^ c ^^ (v ^^ w)) by decide) _ _ _ _

theorem existsRise (a : Pair x s i j p h) (l : s≤u) :
    ∃v : Nat,u≤v ∧ v<u+h ∧ rising x j p v := by
  obtain ⟨v,b,_,f⟩ := Rail.witness a l
  have d : gap x j p (v+1)≠gap x j p v := by
    rw [changes a (Nat.le_trans l b)]
    exact (show ∀a b c : Bool,b≠c → (a ^^ (b ^^ c))≠a by decide) _ _ _ f
  have z := a.large
  have e : ∃r : Nat,u≤r ∧ rising x j p r := by
    cases w : gap x j p v with
    | false =>
      rw [w] at d
      exact ⟨v,b,w,(show ∀b : Bool,b≠false → b=true by decide) _ d⟩
    | true =>
      rw [w] at d
      obtain ⟨t,g,_,c,m⟩ := boundary (gap x j p) (show v+1≤v+h by omega)
        ((show ∀b : Bool,b≠true → b=false by decide) _ d)
        ((repeats a (Nat.le_trans l b)).trans w)
      exact ⟨t,by omega,c,m⟩
  obtain ⟨r,b,w⟩ := e
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases m : r<u+h
    · exact ⟨r,b,m,w⟩
    apply ih (r-h) (by omega) (by omega)
    rw [rising,←repeats a (show s≤r-h by omega),
      ←repeats a (show s≤r-h+1 by omega),show r-h+1+h=r+1 by omega,
      Nat.sub_add_cancel (by omega)]
    exact w

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
