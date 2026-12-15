import Rule30.TwoReachRaceFeedback

/-!
Causal test of a packet output. Change one site at its read tick,
then evolve without further edits. Both the variable-width subtraction
and the geometric growth branch use the changed bit. In the recurrent
XOR family the effect lasts through every subsequent return.
-/
namespace Rule30.Two.Reach.Race
open Recurrent (toggle toggle_one translate)

namespace Machine

def date (w : Machine) := 13*w.r.turns
def site (w : Machine) : Int := 2-6*(w.r.turns:Int)
def edited (w : Machine) (x : Row) := toggle (run x w.date) w.site

theorem one (w : Machine) (x : Row) (j : Int) :
    w.edited x j≠run x w.date j ↔ j=w.site := toggle_one _ _ _

theorem past (w : Machine) : w.date<w.period := by
  have t := w.ticks
  unfold Router.ticks at t
  unfold date
  omega

theorem resume (w : Machine) (x : Row) :
    w.finish x true=run (w.edited x) (w.period-w.date) := by
  have h : Port.probe (w.r.gate x) true=(fun j => w.edited x (j-6*(w.r.turns:Int))) := by
    funext i
    simp only [Port.probe,Router.gate,Recurrent.frame,edited,date,site,toggle,if_true,
      show i-6*(w.r.turns:Int)=2-6*(w.r.turns:Int) ↔ i=2 by omega]
  funext j
  rw [adjusted,h,translate,Int.add_sub_cancel]
  rfl

variable {w : Machine} {x : Row}

private theorem arithmetic {k x y n : Nat} {u p q : Bool} (big : 1<k)
    (a : x+u.toNat=n+k*p.toNat) (b : y+(!u).toNat=n+k*q.toNat) : y≠x := by
  cases u <;> cases p <;> cases q <;> simp at a b <;> omega

theorem different (g : w.Ready x) :
    w.d.final (w.stage x true)≠w.d.final (w.stage x false) := by
  have a := (round g false).decrement
  have b := (round g true).decrement
  rw [(round g false).select,Bool.xor_false] at a
  rw [(round g true).select,Bool.xor_true] at b
  let k := Feedback.Five.Stationary.base w.d.a*Feedback.Five.Stationary.base w.d.b
  have big : 1<k := by
    have p (d : Feedback.Five.Rearm.Command) : 1<Feedback.Five.Stationary.base d := by
      have g : 0<4^d.k := Nat.pow_pos (by decide)
      unfold Feedback.Five.Stationary.base
      rw [Nat.pow_succ]
      omega
    exact Nat.lt_of_lt_of_le (p w.d.a) (Nat.le_mul_of_pos_right _ (by have := p w.d.b;omega))
  change _=w.d.initial+k*_ at a b
  exact arithmetic big a b

theorem invert (g : w.Ready x) (u : w.d.a.a=0) (v : w.d.b.a=0) :
    w.borrow x true=(!w.borrow x false) ∧
    w.finish x true 0=(!w.finish x false 0) := by
  have a := round g false
  have b := round g true
  simp [a.result,b.result,a.choice,b.choice,a.select,b.select,u,v]

end Machine

namespace Decision
variable {d e : Shape} (x : Job d) (y : Job e) (h : Nat)

theorem opposite {u : Machine} {v z : Row} (r : u.r=compile x y h Bool.xor)
    (a : u.d.a.a=0) (b : u.d.b.a=0)
    (p : u.Ready v) (q : u.Ready z) (s : z 0=(!v 0)) (i : Nat) :
    let l := run v (u.period*i)
    let m := run z (u.period*i)
    m 0=(!l 0) ∧ u.borrow m false=(!u.borrow l false) := by
  have step (j : Nat) :
      u.borrow (run z (u.period*j)) false=(!u.borrow (run v (u.period*j)) false) ↔
        run z (u.period*j) 0=(!run v (u.period*j) 0) := by
    have g := Machine.round (Feedback.Five.Guarded.Ready.live p u.ticks u.cells j) false
    have k := Machine.round (Feedback.Five.Guarded.Ready.live q u.ticks u.cells j) false
    rw [g.choice,k.choice,g.select,k.select,r,issue,issue]
    cases tied x y h <;> simp [a]
  induction i with
  | zero =>
    have z₀ : run z (u.period*0) 0=(!run v (u.period*0) 0) := by simpa [run] using s
    exact ⟨z₀,(step 0).mpr z₀⟩
  | succ i ih =>
    have g := Machine.round (Feedback.Five.Guarded.Ready.live p u.ticks u.cells i) false
    have k := Machine.round (Feedback.Five.Guarded.Ready.live q u.ticks u.cells i) false
    have f : run z (u.period*(i+1)) 0=(!run v (u.period*(i+1)) 0) := by
      rw [Nat.mul_succ,run_add,run_add,← u.regular,← u.regular,g.result,k.result,b,ih.2]
      simp
    exact ⟨f,(step _).mpr f⟩

theorem persistent (q : Bool) (n m i j : Nat) :
    let u := build x y h Bool.xor 0 0 n m
    let v := run (u.input q) (u.period*i)
    let l := run v (u.period*(j+1))
    let z := run (u.edited v) (u.period-u.date+u.period*j)
    (∀ k, u.edited v k≠run v u.date k ↔ k=u.site) ∧
      u.d.final (u.stage v true)≠u.d.final (u.stage v false) ∧
      z 0=(!l 0) ∧ u.borrow z false=(!u.borrow l false) := by
  let u := build x y h Bool.xor 0 0 n m
  let v := run (u.input q) (u.period*i)
  have c := u.ready q i
  have a : u.d.a.a=0 := rfl
  have b : u.d.b.a=0 := rfl
  have t := opposite x y h (u:=u) rfl a b (Machine.round c false).next
    (Machine.round c true).next (Machine.invert c a b).2 j
  dsimp only at t ⊢
  rw [u.regular,u.resume,← run_add,← run_add,
    show u.period+u.period*j=u.period*(j+1) by rw [Nat.mul_succ,Nat.add_comm]] at t
  exact ⟨u.one v,Machine.different c,t⟩

end Decision
end Rule30.Two.Reach.Race
