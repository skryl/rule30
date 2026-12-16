import Rule30.TrackSingletonAge

/-! The head and tail each contribute one quarter-period.
The chosen moving tap stays high if only one arrives. Together
they give a half-turn and force a low. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open TrackBeacon (Word tip)
variable (q : Clock) (k : Nat) (u : Word)

def contact := q.row (age q k u) (q.tap (rank k))

theorem highField : contact q k u=
    q.row (2^(3*k)*low q k u.length (tip u)) (q.tap (rank k)) := by
  rw [contact,age,Nat.mul_add,scale,←Nat.mul_assoc (2^(3*k)) (2^96),←Nat.pow_add]
  have := (layout k).2.1
  exact q.periodic _ _ _ _ (q.decreasing (by unfold rank;omega))

theorem noMark (e : pointer k u.length=0) : contact q k u=true := by
  rw [highField,low,e,Nat.add_zero]
  change test q k (adjust q k+(tip u).toNat)=true
  cases tip u
  · rw [Bool.toNat_false,Nat.add_zero]
    exact (rotations q k).2.1
  rw [Bool.toNat_true]
  exact (rotations q k).2.2.1

theorem occupied (e : goal k<u.length) : contact q k u=true :=
  noMark q k u (beyond e)

theorem blank : contact q k []=true :=
  noMark q k [] (by simp [pointer])

private theorem halfAux (f : Nat → Bool) (u : Nat)
    (a : f (u+1)=true) (c : f (u+2)=false) (b : Bool) :
    f (u+b.toNat+1)=(!b) := by
  cases b
  · exact a
  exact c

theorem half (b : Bool) :
    test q k (adjust q k+b.toNat+1)=(!b) :=
  halfAux (test q k) (adjust q k) (rotations q k).2.2.1 (rotations q k).2.2.2 b

theorem together (e : u.length=goal k) (a : 0<goal k) :
    contact q k u=(!tip u) := by
  have f : low q k u.length (tip u)=start+unit k*(adjust q k+(tip u).toNat+1) := by
    rw [low,e,atEnd k a,Nat.mul_succ,Nat.add_assoc]
  rw [highField,f]
  exact half q k _

theorem response (a : 0<goal k) (e : goal k≤u.length) :
    contact q k u=false ↔ u.length=goal k ∧ tip u=true := by
  rcases Nat.eq_or_lt_of_le e with b|b
  · rw [together q k u b.symm a,←b]
    simp
  rw [occupied q k u b]
  simp [Nat.ne_of_gt b]

theorem unarmed (e : goal k=0) : contact q k u=true := by
  cases u
  · exact blank _ _
  exact occupied _ _ _ (by rw [e,List.length_cons];omega)

theorem opportunity (e : contact q k u=false) :
    0<u.length ∧ 0<goal k ∧ u.length≤goal k := by
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction;intro z
    rw [List.length_eq_zero_iff.mp (by omega : u.length=0),blank] at e
    cases e
  · apply Classical.byContradiction;intro z
    rw [unarmed _ _ _ (by omega)] at e
    cases e
  apply Classical.byContradiction;intro z
  rw [occupied _ _ _ (by omega)] at e
  cases e

end Rule30.TrackSingleton
