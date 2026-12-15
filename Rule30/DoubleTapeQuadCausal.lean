import Rule30.DoubleTapeQuadMonitor

/-!
One physical inversion at any X write, including a third debit
bit, suppresses the single stationary report on X=2 and Y=1.
No alteration to any later literal, controller or alarm is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Job
open Two.Feedback
open Five.Triple (Stage)
set_option Elab.async false

variable {u : Job} {v w : List Bool} {b : Bool} {j : Nat}

theorem intervention (f : Test) (two : u.x.amount=2) (lt : j<u.x.n)
    (e : (u.x.bytes j).bits=v++b::w) (r : Stage) :
    let alt := (u.channel f).challenge (u.word f 3) j v.length r
    ∃ q, (q=0 ∨ q=3) ∧ Quad.read (alt (9170*u.x.n))=q ∧
      ∀ t, Report.alarm.fires (alt t) ↔ t=u.date ∧ f (u.y.next .relay q)=true := by
  have bnd : v.length<8 := by
    have y := (u.x.bytes j).width
    rw [e,List.length_append,List.length_cons] at y
    omega
  obtain ⟨q,a,k,m,_,z⟩ := altered (u.ready f 3) (u.fits f) two lt e r
  rw [Nat.zero_add,show (u.channel f).span=9170 by rfl] at k
  rw [Nat.zero_add,u.when] at z
  refine ⟨q,a,m.2.readout,?_⟩
  intro t
  have room : j+1≤u.n := by unfold Job.n;omega
  have early := (u.channel f).stop j v.length r bnd
  rw [show (u.channel f).span=9170 by rfl] at early
  by_cases low : t<(u.channel f).instant j v.length r
  · rw [Channel.challenge,if_pos low,u.exact_time]
    unfold date
    omega
  by_cases cut : t<9170*(j+1)
  · refine iff_of_false ?_ (by unfold date;omega)
    rw [Channel.challenge,if_neg low]
    rw [Channel.challenge,if_neg (by omega)] at k
    exact approach k room (by omega) _ (by omega)
  by_cases high : t<9170*u.n
  · refine iff_of_false ?_ (by unfold date;omega)
    have l := quiet k room (t-9170*(j+1)) (by omega)
    rw [Channel.flow _ _ _ (by omega),show 9170*(j+1)+(t-9170*(j+1))=t by omega] at l
    exact l
  have g := peak z (t-9170*u.n)
  rw [Channel.flow _ _ _ (by omega),show 9170*u.n+(t-9170*u.n)=t by omega] at g
  exact g.trans (and_congr (by unfold date;omega) Iff.rfl)

theorem suppress (two : u.x.amount=2) (one : u.y.amount=1) (lt : j<u.x.n)
    (e : (u.x.bytes j).bits=v++b::w) (r : Stage) :
    let x := u.word shortOne 3
    let c := u.channel shortOne
    let alt := c.challenge x j v.length r
    (∀ a, c.changed x j v.length r a≠run x (c.instant j v.length r) a ↔
      a=Alter.site (decide (j=0)) v.length r) ∧
    (∀ t, Report.alarm.fires (run x t) ↔ t=u.date) ∧
    (∀ t, ¬Report.alarm.fires (alt t)) := by
  refine ⟨(u.channel _).one _ _ _ _,?_,?_⟩
  · intro t
    rw [marked,two,one]
    exact and_iff_left (by decide)
  intro t
  obtain ⟨q,a,_,g⟩ := intervention shortOne two lt e r
  rw [g t,shortOne,decide_eq_true_eq,Fin.ext_iff,u.y.relay,one]
  rcases a with rfl|rfl <;> exact fun h => (by decide : ¬ _) h.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Job
