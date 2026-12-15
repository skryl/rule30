import Rule30.TwoRenewChainStation

/-!
The stationary alarm now tests X after the second signed operation.
An intervention on a freshly written Y place can reverse the sign
on X, the X result and finally this detector.
-/
namespace Rule30.Two.Renewal.Sign.Chain
open Feedback.Five (detector)
open Feedback.Five
open Routing.Op (LeftEq)

def target (q : Query) (a : Pair) := Station.arm (span q a)
def initial (q : Query) (a : Pair) := source q a (target q a)
def origin (q : Query) (a : Pair) := Station.origin (span q a) (drift q a)
def board (q : Query) (a : Pair) := Station.board (initial q a) (span q a) (drift q a)
def input (q : Query) (a : Pair) := Station.install (initial q a) (span q a) (drift q a)
def date (q : Query) (a : Pair) := Station.date (span q a)
def edited (q : Query) (a : Pair) (i : Nat) :=
  Station.edited (initial q a) (span q a) (drift q a) (q.writeTime i) (q.writeSite i)

theorem anchor (q : Query) (a : Pair) :
    Station.anchor (span q a) (drift q a)=6*(a.k+a.l:Int)+10 := by
  unfold Station.anchor Receiver.site Receiver.slack Receiver.chunks
    span drift Query.elapsed Query.distance Pair.duration Pair.offset
  omega

theorem live (q : Query) (a : Pair) :
    LeftEq (arrive (initial q a) (span q a) (drift q a)) (target q a) := by
  rw [initial,full]
  exact (output _ _ _ (issued q a _).1).2.2.2.2

theorem installed (q : Query) (a : Pair) :
    (input q a).row []=board q a := by
  apply Station.built (live q a)
  intro j l
  rw [initial,source,Query.initial,if_neg (by omega),if_neg (by omega)]

theorem alarm (q : Query) (a : Pair) (t : Nat) :
    detector.fires (run (board q a) t) ↔ t=date q a ∧ firstZero q a=true ∧ a.x≤1 := by
  obtain ⟨h,e⟩ := issued q a (target q a)
  obtain ⟨_,v,r,_⟩ := output _ _ _ h
  rw [board,Station.alarm (live q a) t,initial,full,r,v,e,decide_eq_true_eq,result]
  unfold date
  cases firstZero q a <;> simp <;> omega

theorem complete (q : Query) (a : Pair) (t : Nat) :
    detector.fires (run ((input q a).row []) t) ↔
      t=date q a ∧ ¬q.halts ∧ a.y≤1 ∧ a.x≤1 := by
  rw [installed,alarm,firstZero,Query.amount,←q.accepted]
  cases q.accept <;> simp <;> omega

theorem single (q : Query) (a : Pair) (i : Nat) (j : Int) :
    edited q a i j≠run (board q a) (q.writeTime i) j ↔ j=origin q a+q.writeSite i :=
  Recurrent.toggle_one _ _ _

theorem effect (q : Query) (a : Pair) {i : Nat} (p : i<a.k) (t : Nat) :
    detector.fires (run (edited q a i) t) ↔ q.writeTime i+t=date q a ∧
      (firstZero q a ^^ exposed a i)=true ∧ a.x≤1 := by
  obtain ⟨h,e⟩ := revised q a (target q a) p
  obtain ⟨_,v,r,_,g⟩ := output _ _ _ h
  have l : q.writeTime i≤span q a := by
    unfold span Query.elapsed Query.writeTime;omega
  have b : -(q.writeTime i:Int)≤Station.anchor (span q a) (drift q a)+q.writeSite i := by
    rw [anchor]
    unfold Query.writeTime Query.writeSite
    omega
  have m : LeftEq (arrive (cut (initial q a) (q.writeTime i) (q.writeSite i))
      (span q a-q.writeTime i) (drift q a)) (target q a) := by
    rw [initial,after_cut _ _ _ p]
    exact g
  rw [edited,Station.resumed (live q a) l b m t,initial,after_cut _ _ _ p,r,v,e,
    decide_eq_true_eq,result]
  unfold date
  cases firstZero q a ^^ exposed a i <;> simp <;> omega

end Rule30.Two.Renewal.Sign.Chain
