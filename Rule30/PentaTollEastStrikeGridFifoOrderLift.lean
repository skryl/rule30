import Rule30.PentaTollEastStrikeGridFifoOrderRun

/-! Every transmitted symbol is the physical head on the same row
as the single stationary alarm. Optional slots that do not carry a
symbol are quiet throughout their full duration. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 690

inductive Printed : Bool → Script → Row → Row → Prop where
  | done (q : Bool) (x : Row) : Printed q [] x x
  | more {q : Bool} {a : Op} {r : Script} {x y : Row} :
      Growth.read x=a.face.value q → x 2=q → Still x 524288 →
      Printed (a.put q) r (run x 524288) y → Printed q (a::r) x y

variable {x y : Row} {q p e : Bool} {a : Op} {u v : Word} {r s : Script} {k : Nat}

theorem Printed.follow (h : Printed q r x y) (w : Walk p u (symbols q r) e v)
    (g : Journey (config e v) y) : Ready (config p u) x := by
  induction h generalizing p u with
  | done =>
    rw [symbols] at w
    cases w
    exact prepared g
  | @more q a r x y l _ b _ ih =>
    rw [symbols] at w
    by_cases t : a.face.valid q=true
    · rw [if_pos t] at w
      cases w with
      | take z => exact prepared (enter l b (ih z g))
    rw [if_neg t] at w
    exact wait b (ih w g)

theorem Printed.fromStart (h : Printed q (a::r) x y) (f : a.face.valid q=true)
    (w : Walk p u (symbols q (a::r)) e v) (g : Journey (config e v) y) :
    Journey (config p u) x := by
  rw [symbols,if_pos f] at w
  cases w with
  | take z =>
    cases h with
    | more l _ b j => exact enter l b (j.follow z g)

theorem still (l : k<r.length) : Still ((job r).slot k) 524288 := by
  intro t b
  rw [Spool.Job.slot,←run_add,exactTimes]
  rintro ⟨_,j,d,_,z⟩
  omega

theorem segment (d : k+s.length=r.length)
    (h : ∀j,state false r (k+j)=state q s j) :
    Printed q s ((job r).slot k) ((job r).slot r.length) := by
  induction s generalizing q k with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at d
    subst k
    exact .done _ _
  | cons a s ih =>
    rw [List.length_cons] at d
    have m := (bound r).1
    have l : k<(job r).size := by omega
    have t := front (a:=a) (s:=s) (q:=q) l (h 0)
    refine .more ?_ t.2 (still (by omega)) ?_
    · rw [Growth.read,low l,if_neg (by decide),t.1]
    rw [Spool.Job.next]
    apply ih (by omega)
    intro j
    rw [show k+1+j=k+(j+1) by omega,h,state]

theorem printed (r : Script) :
    Printed false r (job r).row ((job r).slot r.length) := by
  exact segment (r:=r) (k:=0) (by omega) (fun j => by rw [Nat.zero_add])

theorem boundary (r : Script) (q : Bool) : state q r r.length=state (finishFlag q r) [] 0 := by
  induction r generalizing q with
  | nil => rfl
  | cons a r ih => exact ih (a.put q)

theorem delivered (h : finishFlag false r=true) :
    Growth.read ((job r).slot r.length)=true := by
  have l := (bound r).1
  have f : Two.Feedback.Five.Held ((job r).slot r.length) ((job r).stock r.length)
      (state false r r.length) := (valid r).runs (Nat.le_of_lt l)
  rw [boundary,h] at f
  rw [Growth.read,low l,if_neg (by decide)]
  exact Stem.sample f 7 (by decide)

theorem alternate (h : Routing.Op.LeftEq x Anchor.stock) : Pulse (run x 7) false := by
  intro k
  rw [←run_add,Growth.read,Anchor.field h _ _ (by decide),Anchor.field h _ _ (by decide)]
  by_cases t : k%2=1
  · rw [HiddenTile.Siren.same (t:=7+7*k) (s:=0) (by omega),decide_eq_true t]
    rw [if_pos (by decide +kernel)]
    decide +kernel
  rw [HiddenTile.Siren.same (t:=7+7*k) (s:=7) (by omega),decide_eq_false t]
  rw [if_pos (by decide +kernel)]
  decide +kernel

theorem noReport (h : finishFlag false r=true) :
    ¬Plate.alarm.eventually ((job r).slot r.length) := by
  rintro ⟨t,e⟩
  rw [Spool.Job.slot,←run_add,exactTimes,h] at e
  exact Bool.false_ne_true e.1.symm

theorem oneMore (n d : Nat) (l : 0<d) (r : Growth.read x=true) (s : Still x d)
    (j : Journey (odd n) (run x d)) : Journey (even n) x := by
  have a := evenNext n
  rw [←a] at j
  rw [even,copies] at j ⊢
  change Journey (CTS.next (config false (true::false::copies pair n))) _ at j
  rw [one] at j
  exact .step r l s j

theorem sustain (h : finishFlag false r=true) (n : Nat) :
    Journey (even n) ((job r).slot r.length) := by
  let d := 524288*((job r).size-r.length)+7
  have w : run ((job r).slot r.length) d=run (run (job r).row (job r).date) 7 := by
    have := (bound r).1
    rw [Spool.Job.slot,←run_add,←run_add,Spool.Job.date,show 524288*r.length+d=
      524288*(job r).size+7 by unfold d;omega]
  have a := silentForever (noReport h) d
  refine oneMore n d (by unfold d;omega) (delivered h) a.2 (.odd n ?_ a.1)
  rw [w]
  exact alternate (valid r).done

theorem exhausted (h : finishFlag false r=false) (p : Bool) :
    Journey (config p []) ((job r).slot r.length) := by
  apply Journey.stop
  refine ⟨69537,?_⟩
  rw [Spool.Job.slot,←run_add,exactTimes]
  exact ⟨h,r.length,Nat.le_refl _,(bound r).1,rfl⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
