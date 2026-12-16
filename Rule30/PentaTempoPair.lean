import Rule30.PentaTempoTree
import Rule30.PentaTempoSeal

/-! An address adapter and its reverse have a fixed combined width
and cost even when the individual traces vary. -/
namespace Rule30.Penta.Tempo
set_option Elab.async false

def route : Tape → Tape → Tape
  | p::i,q::j => padded p q (route i j)
  | _,_ => []

def bill : Tape → Tape → Nat
  | p::i,q::j => cost [] (padded p q (route i j)) + bill i j
  | _,_ => 0

def pairWidth : Nat → Nat
  | 0 => 0
  | n+1 => 6*pairWidth n+20

def pairCost : Nat → Nat
  | 0 => 0
  | n+1 => 10*pairWidth n+20+pairCost n

theorem routeRun (P i j : Tape) (e : i.length=j.length) :
    Flow P i j (route i j) [] (bill i j) := by
  induction i generalizing j with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero e.symm]
    exact Flow.stop _ _
  | cons p i ih =>
    cases j with
    | nil => contradiction
    | cons q j =>
      have f : cost P (padded p q (route i j))=cost [] (padded p q (route i j)) := by
        have := sealCost P p q (route i j)
        have := sealCost [] p q (route i j)
        omega
      rw [route,bill,←f]
      exact Flow.head (sealRun _ _ _ _) (ih _ (Nat.succ.inj e))

theorem pair_size (i j : Tape) (e : i.length=j.length) :
    (route i j).length+(route j i).length=pairWidth i.length ∧
    bill i j+bill j i=pairCost i.length := by
  induction i generalizing j with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero e.symm]
    exact ⟨rfl,rfl⟩
  | cons p i ih =>
    cases j with
    | nil => contradiction
    | cons q j =>
      obtain ⟨a,b⟩ := ih j (Nat.succ.inj e)
      rw [route,route,bill,bill,List.length_cons,pairWidth,pairCost]
      have := sealWidth p q (route i j)
      have := sealWidth q p (route j i)
      have := sealCost [] p q (route i j)
      have := sealCost [] q p (route j i)
      omega

def sleeve (i j : Tape) := let w := route i j; padded 0 0 (fork w w)
def fee (i j : Tape) := 7200*(route i j).length+10+bill i j

def beltWidth (n : Nat) := 2292*pairWidth n+20
def beltCost (n : Nat) := 7200*pairWidth n+20+pairCost n

theorem sleeveWidth (i j : Tape) : (sleeve i j).length=2292*(route i j).length+10 := by
  have h := sealWidth 0 0 (fork (route i j) (route i j))
  rw [forkWidth,show (0 : Digit).val=0 by rfl] at h
  dsimp only [sleeve]
  omega

theorem belt (i j : Tape) (e : i.length=j.length) :
    (sleeve i j).length+(sleeve j i).length=beltWidth i.length ∧
    fee i j+fee j i=beltCost i.length := by
  obtain ⟨a,b⟩ := pair_size i j e
  rw [sleeveWidth,sleeveWidth,fee,fee,beltWidth,beltCost]
  omega

theorem sleeveRun (P : Tape) (q : Bool) (i j : Tape) (e : i.length=j.length) :
    Flow P (channel q i) (channel q j) (sleeve i j) [] (fee i j) := by
  let w := route i j
  have x := forkRun P q w w
  rw [ite_self] at x
  have f := Flow.head (sealRun P 0 0 _) (x.follow (routeRun P i j e))
  have h := sealCost P 0 0 (fork w w)
  rw [forkWidth,show (0 : Digit).val=0 by rfl] at h
  have k : cost P (padded 0 0 (fork w w))+
      (1690*w.length+1690*w.length+bill i j)=fee i j := by
    unfold fee
    change _ = 7200*w.length+10+_
    omega
  rw [k] at f
  exact f

end Rule30.Penta.Tempo
