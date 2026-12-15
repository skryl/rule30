import Rule30.DoubleTapePentColumnTail
import Rule30.DoubleTapePentPeriod

/-! A period comparison of site −535 reads a change in the zero flag
without polling any boundary. The statement covers arbitrary maps of cost ten. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace strip)
variable {x y z : Row} {p : Stream} {v : Loop} {s q : State} {i t n k : Nat}

theorem later (h : Flash.Regular 10 p) (a : Stream.Ready p i x s)
    (l : 1118≤t) (u : t<6566) :
    trace x t=strip true false ((p i).next s) true t := by
  have c := (output (h i) a.prepared a.2).late (Stream.supply p (i+1)) l u
  rwa [trace,←run_add,Nat.add_sub_of_le (by omega)] at c

def sample (p : Stream) (s : State) (i : Nat) := Stream.state p s (i+1)

theorem later_sample (h : Flash.Regular 10 p) (s : State) (i : Nat)
    (l : 1118≤t) (u : t<6566) :
    trace (Stream.input p s) (6566*i+t)=
      if t=1253 then decide (sample p s i=0) else strip true false 1 true t := by
  have a := (Stream.execute p s i).1
  rw [h.clock] at a
  rw [trace,run_add]
  exact (later h a l u).trans (exceptional l)

theorem read (h : Flash.Regular 10 p) (s : State) (i : Nat) :
    trace (Stream.input p s) (6566*i+1253)=decide (sample p s i=0) := by
  rw [later_sample h s i (by decide) (by decide),if_pos rfl]

theorem compare (h : Flash.Regular 10 p) (r : Stream.Repeats p n k)
    (s q : State) (g : n≤i) (u : t<6566) (d : t≠1253) :
    trace (Stream.input p s) (6566*(i+k)+t)=trace (Stream.input p q) (6566*i+t) := by
  by_cases l : t<1118
  · have a := (Stream.execute p s (i+k)).1
    have b := (Stream.execute p q i).1
    rw [h.clock] at a b
    have c := a.prepared
    have e : Stream.tape p (i+k+1)=Stream.tape p (i+1) := by
      rw [show i+k+1=i+1+k by omega]
      exact Stream.repeated (fun j w => r.2 j (by omega))
    rw [e,r.2 i g] at c
    rw [trace,trace,run_add,run_add]
    exact early (h i) c b.prepared l
  rw [later_sample h _ _ (by omega) u,later_sample h _ _ (by omega) u,if_neg d,if_neg d]

def change (k : Nat) (x : Row) (t : Nat) :=
  trace x (6566*k+t)≠trace x t

theorem break_iff (h : Flash.Regular 10 p) (r : Stream.Repeats p 0 k)
    (s : State) (i : Nat) (u : t<6566) :
    change k (Stream.input p s) (6566*i+t) ↔
      t=1253 ∧ ¬(sample p s (i+k)=0 ↔ sample p s i=0) := by
  rw [change,show 6566*k+(6566*i+t)=6566*(i+k)+t by omega]
  by_cases d : t=1253
  · subst t
    simp only [read h,true_and,ne_eq,decide_eq_decide]
  simp [compare h r s s (Nat.zero_le i) u d,d]

theorem all_ticks (h : Flash.Regular 10 p) (r : Stream.Repeats p 0 k)
    (s : State) (t : Nat) :
    change k (Stream.input p s) t ↔
      t%6566=1253 ∧ ¬(sample p s (t/6566+k)=0 ↔ sample p s (t/6566)=0) := by
  have b := break_iff h r s (t/6566) (Nat.mod_lt t (by decide : 0<6566))
  rwa [Nat.div_add_mod] at b

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
