import Rule30.DoubleRelayFerryRead

/-!
One selected cell changes which register receives every remaining
credit. At the balanced pay checkpoint both source amounts are equal
and unbounded. Both the unedited and edited rows decode to legal
executions all the way through their opposite terminal decisions.
-/
namespace Rule30.Two.Ferry
open Choice (board center distance)
open Choice.Index (tag)
open Recurrent Feedback.Wall

def fork (x y : Nat) (g : Bool) (k : Nat) (f : Bool) :=
  let z := run (install x y g) (1040*k+524)
  if f then toggle z (center (max x y-k) (padding x y)-168) else z

theorem justOne (x y : Nat) (g : Bool) (k : Nat) (i : Int) :
    fork x y g k true i≠fork x y g k false i ↔ i=center (max x y-k) (padding x y)-168 :=
  toggle_one _ _ _

theorem matchesFork (x y : Nat) (g : Bool) (k : Nat) (f : Bool) :
    Matches x y g (1040*k+524) (fork x y g k f) := by
  have a : Matches x y g (1040*k+524) (run (install x y g) (1040*k+524)) := fun _ _ => rfl
  cases f
  · exact a
  exact a.changed _ (by unfold center extent distance;omega)

private theorem atPay {x y k n : Nat} {r : Row} {g : Bool} (e : max x y-k=n+1)
    (h : run (install x y g) (1040*k)=board r (n+1) (padding x y)) (f : Bool) :
    fork x y g k f=payRow r n (padding x y) f := by
  simp only [fork,run_add,h,e,payRow,Choice.edit,Choice.delay,Choice.site,if_true,
    Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Int.sub_eq_add_neg]

/-- Two equal amount readings and a live choice of INC instruction.
The two paths are both ordinary legal source/Rule 30 pairs. -/
theorem decisive (x y q : Nat) (g f : Bool) (p : 0<q) (h : max x y=min x y+2*q+1)
    (b : Nat) (hb : tag (extent x y)+↑(1040*max x y+8:Nat)≤b) :
    let k := min x y+q
    let z := fork x y g k f
    let u := decide (y<x) ^^ f
    current z b=some ⟨.pay u,q,q⟩ ∧ View ⟨.pay u,q,q⟩ z ∧
    (∀ t : Nat, 0<t → t<516 → current (run z t) b=none) ∧
    (∀ i≤q, ∀ t<1040, t≤1040*(q-i)+8 →
      current (run z (516+1040*i+t)) b=checkpoint (.send (q-i) (q+1+i)) u t) ∧
    (∀ i≤q, View ((Job.send (q-i) (q+1+i)).source u) (run z (516+1040*i))) ∧
    View ⟨endPC u,if u then 0 else 2*q+1,if u then 2*q+1 else 0⟩
      (run z (516+1040*q+8)) ∧
    (∀ t, detector.fires (run z t) ↔ 1040*k+524+t=13*extent x y+4 ∧ u=false) := by
  let k := min x y+q
  let d := padding x y
  have e : max x y-k=q+1 := by unfold k;omega
  obtain ⟨r,a,l⟩ := balance x y q g p h
  have atZ := atPay e l f
  have saved := matchesFork x y g k f
  rw [atZ] at saved
  have m := a.midpoint f
  have j := a.redirect f
  have c : Valid (x+y) k (.send (q+1) q) := by unfold Valid k;omega
  dsimp only
  change current (fork x y g k f) b=_ ∧ _
  rw [atZ]
  refine ⟨?_,m.1,?_,?_,j.2.2.1,m.2.2.1,?_⟩
  · rw [saved.current (by decide) (by omega) (by omega),e]
    have u := a.payAt c f
    simp only [Job.pays,Job.pick,if_true,Job.due,Job.left,Job.credit,Nat.add_sub_cancel,
      ite_self] at u
    exact u
  · intro t lo hi
    have w := saved.advance t
    rw [Nat.add_assoc] at w
    rw [w.current (by omega) (by omega) (by omega)]
    simp [inspect,show 524+t≠524 by omega,show 524+t≠8 by omega,show 524+t≠5 by omega]
  · intro i li t lt tt
    have w := saved.advance (516+1040*i+t)
    rw [show 1040*k+524+(516+1040*i+t)=1040*(k+1+i)+t by omega] at w
    rw [w.current lt (by omega) (by omega),show max x y-(k+1+i)=q-i by omega,
      run_add,run_add,resume]
    have v := a.afterPay f
    rw [(a.chosen f).2.2] at v
    have v' : Ready (Choice.returned r false f) q (.send q (q+1)) (decide (y<x) ^^ f) d := v
    obtain ⟨u,y0⟩ := v'.transfer i li
    rw [y0]
    exact u.inspect (by unfold Valid k;omega) t tt
  intro t
  rw [j.2.2.2.2]
  exact and_congr (by unfold Choice.time extent distance;omega) Iff.rfl

end Rule30.Two.Ferry
