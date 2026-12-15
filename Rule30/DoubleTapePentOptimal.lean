import Rule30.DoubleTapePentCausal
import Rule30.TwoDebitCut

/-!
The five-label station attains the sharp information bound for
four successive debits. Give it a common zero continuation after
a four-bit prefix. The measured high digit of each of the four
writes distinguishes a different pair of adjacent prefixes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Optimal
open Two.Feedback
open Two.DebitCut (Correct high borrow)
set_option Elab.async false

def test (x : Nat) : Bank := ⟨(Code.bank x).limb,1⟩
def row (x : Nat) := run (Stream.input (test x).script 4) 17512
def store (x : Nat) := Pent.read (row x)
def see (q : State) (j : Nat) := decide (q.val<j)
def cell (y : Row) (i : Fin 4) := (Limb.observed false y (Limb.write i)).headD false

theorem amount {x : Nat} (lo : x<16) : (test x).amount=x := by
  have e : (test x).bits=Three.Tandem.Bytes.digits x (2*2) := Code.lower x 2
  rw [Bank.amount,e]
  exact Three.Tandem.Bytes.fit _ _ lo

theorem measured (x : Nat) : store x=(test x).next 4 := (Bank.stream (test x) 4).2

theorem correct : Correct 16 4 store see := by
  intro x lo j _ le
  rw [see,measured,Bank.chosen,amount lo,borrow lo (by omega),Bool.eq_iff_iff,
    decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem probe {y : Row} {q : State} (h : Alter.zero.Trace false y q) (i : Fin 4) :
    cell y i=see q (i.val+1) := by
  have f : ∀ r : Fin 4, r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by decide
  rw [cell]
  rcases f i with rfl|rfl|rfl|rfl
  · rw [h.first]
    exact (by decide +kernel : ∀ a : State,
      ((Five.Fourth.flags 2 a).first [false,false]).headD false=see a 1) _
  · rw [h.second]
    exact (by decide +kernel : ∀ a : State,
      ((Five.Fourth.flags 2 a).second [false,false]).headD false=see a 2) _
  · rw [h.third]
    exact (by decide +kernel : ∀ a : State,
      ((Five.Fourth.flags 2 a).third [false,false]).headD false=see a 3) _
  rw [h.fourth]
  exact (by decide +kernel : ∀ a : State,
    ((Five.Fourth.flags 2 a).fourth [false,false]).headD false=see a 4) _

theorem next_limb {x : Nat} (lo : x<16) : Alter.zero.Trace false (row x) (store x) := by
  have a := (Stream.execute (test x).script 4 2).1
  rw [Bank.clock] at a
  have b : (test x).limb 2=Alter.zero := by
    change Code.limb (x/16)=_
    rw [Nat.div_eq_of_lt lo]
    rfl
  have e := (Limb.send (u:=(test x).limb 2) (low:=false) a.prepared a.2).1
  rw [b] at e
  rw [measured]
  exact e

theorem physical {x : Nat} (lo : x<16) (i : Fin 4) :
    cell (row x) i=high 16 x (i.val+1) := by
  rw [probe (next_limb lo)]
  exact correct x lo _ (by omega) (by omega)

theorem sharp {k : Nat} {f : Nat → Fin k} {g : Fin k → Nat → Bool}
    (a : ∀ x<16, ∀ i : Fin 4, g (f x) (i.val+1)=cell (row x) i) : 5≤k := by
  apply Two.DebitCut.necessary (m:=16) (k:=4) (f:=f) (read:=g) _ (by decide)
  intro x lo j pos le
  let i : Fin 4 := ⟨j-1,by omega⟩
  have b := (a x lo i).trans (physical lo i)
  rwa [show i.val+1=j by change j-1+1=j;omega] at b

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Optimal
