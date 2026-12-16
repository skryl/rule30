import Rule30.PentaPursuitCost

/-! If a sufficiently small cursor is still near the target
by the launch, it cannot leave that ray again. Otherwise all
these direct contacts have already escaped ahead of it. -/
namespace Rule30.Penta.Pursuit
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board age)
open Observer (row headDate headSite opened)
set_option Elab.async false
variable {N R t r D n m : Nat} {p : CTS.Program} {w : List Bool}

theorem split (c : Cursor (row p w) N R) (h : Small c r D) :
    (∀u,age p w≤u → c.ray u<front p w r D) ∨
    (∀u,age p w≤u → c.ray u=c.ray (age p w) ∧ ∃v,v<u ∧ c.output v=c.output u) := by
  by_cases e : front p w r D≤c.ray (age p w)
  · right
    have f := byLaunch c h (Nat.le_refl _) e
    intro u g
    have q := f.1 _ g
    exact ⟨q,(byLaunch c h g (by omega)).2⟩
  left
  intro u g
  have a := c.causal _ _ g
  omega

theorem starts (p q : CTS.Program) (w : List Bool) (n : Nat) :
    age p w≤headDate p q w n := by
  have a : age p w≤opened p q w n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans ih (Nat.le_of_lt (Observer.later ..))
  exact Nat.le_trans a (Nat.le_add_right _ _)

theorem order (p q : CTS.Program) (w : List Bool) (e : n<m) :
    headDate p q w n<headDate p q w m := by
  induction m with
  | zero => omega
  | succ m ih =>
    have a := Nat.lt_of_lt_of_le (Observer.order p q w m).2 (Observer.order p q w (m+1)).1
    by_cases g : n=m
    · rw [g];exact a
    exact Nat.lt_trans (ih (by omega)) a

def Visits (c : Cursor (row p w) N R) (q : CTS.Program) (n D : Nat) :=
  let j := c.site (headDate p q w n)
  headSite p q w n-↑D≤j ∧ j≤headSite p q w n+↑D

theorem near (c : Cursor (row p w) N R) {q : CTS.Program} (e : Visits c q n D) :
    front p w (3*n+1) D≤c.ray (headDate p q w n) ∧
    c.ray (headDate p q w n)≤(board p w).tap (3*n+1)+↑D := by
  simp only [Visits,Cursor.site,headSite] at e
  unfold front;omega

theorem locked (c : Cursor (row p w) N R) {q : CTS.Program} (e : Visits c q n D)
    (h : Small c (3*n+1) D) : c.Locked (headDate p q w n) :=
  byLaunch c h (starts p q w n) (near c e).1

theorem pair (c : Cursor (row p w) N R) {q : CTS.Program} (e : Visits c q n D)
    (g : Visits c q m D) (a : 3*n+2*D<3*m) :
    2^(2*w.length)<N*room c D*2^overhead (3*n+1) D R p := by
  apply Nat.lt_of_not_ge
  intro h
  have f := (locked c e h).1 _ (Nat.le_of_lt (order p q w (by omega : n<m)))
  have b := (near c e).1
  have d := (near c g).2
  have u := spacing (board p w) (3*n+1) (3*m-3*n)
  rw [show 3*n+1+(3*m-3*n)=3*m+1 by omega] at u
  unfold front at b
  omega

theorem bits (c : Cursor (row p w) N R) {q : CTS.Program} (e : Visits c q n D)
    (g : Visits c q m D) (a : 3*n+2*D<3*m)
    {M B : Nat} (memory : N≤2^M) (start : room c D≤2^B) :
    2*w.length<M+B+2*(3*n+1)+D+R+width p+7 := by
  have s := Nat.mul_le_mul_right (2^overhead (3*n+1) D R p) (Nat.mul_le_mul memory start)
  have v := Nat.lt_of_lt_of_le (pair c e g a) s
  rw [←Nat.pow_add,←Nat.pow_add,Nat.pow_lt_pow_iff_right (by decide : 1<2)] at v
  unfold overhead at v
  omega

theorem exactBits (c : Cursor (row p w) N R) {q : CTS.Program}
    (e : c.site (headDate p q w n)=headSite p q w n)
    (g : c.site (headDate p q w m)=headSite p q w m) (a : n<m)
    {M B : Nat} (memory : N≤2^M) (start : (c.ray 0).toNat+5≤2^B) :
    2*w.length<M+B+6*n+R+width p+9 := by
  have u : Visits c q n 0 := by simp [Visits,e]
  have v : Visits c q m 0 := by simp [Visits,g]
  have l := bits c u v (by omega) memory start
  omega

end Rule30.Penta.Pursuit
