import Rule30.TrackChimeConeResult

/-! Separate diagnostic runs. Toggle only the endpoint of the first
loss in the earlier window. The second report can move earlier, move
later, or remain unchanged. -/
namespace Rule30.TrackChime.Cone
open HiddenTile.Ivy.Fifo (Word line)
open Short (altered durationAt Choices)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {x : Row} {t d k n q : Nat}

theorem miss (e : LossTime x (t+d) q k) (v : k≤d) :
    altered x t k d (k-5)=false := by
  have h := e.forecast
  have a := e.actual.1
  have s (i : Nat) (z : i<k) :
      Short.resume (Short.localEdit x t k) (t+k) (d-k) i=Short.rhythm i :=
    (Short.earlierEq _ _ _ _ _ v z).trans (h.1 _ z)
  have z := Short.arrivalNe x t d k v
  rw [h.2] at z
  have f := Bool.eq_not_of_ne z
  rw [Bool.not_not] at f
  rw [altered,Short.resumed,Nat.sub_add_cancel a,s _ (by omega),s _ (by omega),
    s _ (by omega),s _ (by omega),s _ (by omega),f]
  have b := Short.legal (k-5) false
  rw [Nat.sub_add_cancel a,Bool.xor_false] at b
  exact b

theorem pushed (e : LossTime x (t+d) q k) (v : k≤d) :
    k<durationAt (altered x t k d) (3*q) := by
  have l := e.actual.1
  have f := e.fast
  have a (j : Nat) (h : j≤k-5) : altered x t k d j=false := by
    by_cases u : j=k-5
    · rw [u];exact miss e v
    rw [Short.earlierAlarm _ _ _ _ _ v (by omega)]
    exact e.actual.2.1 _ (by omega)
  have r := (Odometer.first_spec (altered x t k d) (3*(3*q))).2.2
  unfold durationAt
  by_cases b : Odometer.first (altered x t k d) (3*(3*q))≤k-5
  · have := r (a _ b)
    omega
  omega

theorem moved (e : LossTime x (t+d) q k) (v : n≤d) (a : 5≤n) (b : n≠k) :
    durationAt (altered x t n d) (3*q)=min n k := by
  have g := e.fast
  have u := e.actual.1
  exact Short.exactWait (by omega) (Short.earliest x t d n k v a e.actual b) (by omega)

theorem response (e : LossTime x (t+d) q k) (v : n≤d) (a : 5≤n) :
    let j := durationAt (altered x t n d) (3*q)
    (j<k ↔ n<k) ∧ (k<j ↔ n=k) ∧ (j=k ↔ k<n) := by
  dsimp only
  by_cases b : n=k
  · subst n
    have := pushed e v
    omega
  rw [moved e v a b]
  omega

variable (p : CTS.Program) (w : Word) (c : Choices)

def test (x : Row) (i : Nat) :=
  durationAt (altered x (left p w x c i) (here p w x c i)
    (right p w x c i-left p w x c i)) (3*half p w i)

theorem diagnostic (i : Nat) :
    let changed := test p w c (row p w) i
    let ordinary := there p w (row p w) c i
    (changed<ordinary ↔ (line p w i).head?=some false) ∧
    (ordinary<changed ↔ (line p w i).head?=some true) ∧
    (ordinary=changed ↔ line p w i=[]) := by
  have g := outcome p w c i
  rw [relative] at g
  have a := (events p w c i).1
  have b := (events p w c i).2
  have u := travel p w (row p w) c i
  have f := a.fast
  let t := left p w (row p w) c i
  let d := right p w (row p w) c i-t
  have k : right p w (row p w) c i=t+d := by unfold d t;omega
  have z := b.reading
  rw [k] at b
  have v := response b (n:=here p w (row p w) c i)
    (by rw [here,a.reading];unfold d t;omega) (by rw [here,a.reading];exact a.actual.1)
  dsimp only [test,there] at g v ⊢
  rw [z] at g ⊢
  unfold d t at v
  refine ⟨v.1.trans (Iff.trans ?_ g.1),v.2.1.trans (Iff.trans ?_ g.2.1),
    (eq_comm.trans v.2.2).trans (Iff.trans ?_ g.2.2)⟩
  all_goals omega

end Rule30.TrackChime.Cone
