import Rule30.CompassBellCrestGridSeriesHeight

/-!
The rightmost sentinel timestamps a fresh installation. Equality
of later rows allows cancellation of their common elapsed time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port injective)

variable {a b : Bank} {d t : Nat}

theorem threshold (a : Bank) (m : Nat) :
    layout a (firstPort .gt m)=(if m=first a then !base (firstPort .gt m)
      else base (firstPort .gt m)) := by
  have g : firstPort .gt m∉(sites a).map (secondPort .gt) := by
    intro z
    obtain ⟨j,_,q⟩ := List.mem_map.mp z
    exact (separate .gt m j) q.symm
  have w : firstPort .gt m=firstPort .gt (first a) ↔ m=first a := by
    unfold firstPort origin;omega
  simp only [layout,ridge,g,or_false,w]

theorem decode (e : layout a=layout b) : a=b := by
  have y := endOf a
  rw [e] at y
  have z := y.unique (endOf b)
  have h : a.h=b.h := by
    by_cases g : a.h<b.h
    · have := higher g;omega
    by_cases g : b.h<a.h
    · have := higher g;omega
    omega
  have n : a.n=b.n := by
    have q := congrFun e (firstPort .gt (first a))
    rw [threshold,threshold,if_pos rfl] at q
    split at q
    · next p =>
      unfold first at p;rw [h] at p
      exact injective _ p
    simp at q
  have m : a.mask=b.mask := by
    apply List.ext_getElem (by rw [a.shape,b.shape,h])
    intro i u v
    have r := bit a i u
    rw [e,h,bit b i v,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v] at r
    cases p : a.mask[i] <;> cases q : b.mask[i] <;> simp [p,q] at r ⊢
  cases a;cases b;simp_all

theorem ahead (a : Bank) (t : Nat) (i : Int) (l : tip a.h+↑t<i) :
    run (layout a) t i=base (i-41*↑t) := by
  rw [←drift]
  exact ((endOf a).after t).2 _ l

theorem cancel (e : run (layout a) (d+t)=run (layout b) t) :
    run (layout a) d=layout b := by
  have f := e
  rw [run_add] at f
  apply Classical.byContradiction
  intro h
  apply run_ne_of_bounded (r:=max (tip a.h+d) (tip b.h)) h _ t f
  intro i l
  have q := congrFun e (i+41*↑t)
  rw [ahead _ _ _ (by omega),ahead _ _ _ (by omega),
    show i+41*↑t-41*↑(d+t)=i-41*↑d by omega,Int.add_sub_cancel] at q
  rw [ahead _ _ _ (by omega),(endOf b).2 _ (by omega),q]

theorem age (e : run (layout a) d=layout b) : d=0 ∨ (a.h<b.h ∧ 533≤d) := by
  have g : run base d=base := by
    funext i
    let k := (tip a.h+d+tip b.h+1-i).toNat
    have pa : 0≤tip a.h := by unfold tip sensor secondPort origin;omega
    have pb : 0≤tip b.h := by unfold tip sensor secondPort origin;omega
    have u := congrFun e (i+533*↑k)
    rw [ahead _ _ _ (by unfold k;omega),(endOf b).2 _ (by unfold k;omega)]
      at u
    rw [drift]
    unfold base at u ⊢
    rwa [show ((i+533*↑k-41*↑d-1)%533).toNat=((i-41*↑d-1)%533).toNat by omega,
      show ((i+533*↑k-1)%533).toNat=((i-1)%533).toNat by omega] at u
  have p := (endOf a).after d
  rw [e,g] at p
  have z := p.unique (endOf b)
  by_cases l : d=0
  · exact .inl l
  right
  constructor
  · rcases Nat.lt_trichotomy a.h b.h with q|q|q
    · exact q
    · rw [q] at z;omega
    have := higher q;omega
  unfold tip sensor secondPort origin at z
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
