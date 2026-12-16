import Rule30.HiddenTileHollySixteenTenCountRun

/-! Missing highs in one fixed column reflect the current register.
The first loss depends on the data, with common initial controls. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Count
open Fir (view)

variable {x y v : Row} {i a : State} {t : Nat}

theorem signal (g : Present x (turn y) i) :
    run x 1343 sensor=decide (i≠0) := by
  have e := (launched g).free.hears (j:= -103) (t:=690) (by unfold rail;omega) (by omega)
  rw [start,Fir.view_run,view,←run_add] at e
  change run x 1343 sensor=_ at e
  rw [e]
  exact (by decide +kernel : ∀j : State,
    (if (-103:Int)= -103 ∧ key j=15 ∧ (690:Nat)=690 then false
      else Rotor.Front.Pair.Compass.stock (75+690) (-103-↑(690:Nat)))=decide (j≠0)) i

theorem other (g : Present x (turn y) i) (h : Present v (turn y) a)
    (l : t≤13263) (d : t≠1343) : run x t sensor=run v t sensor := by
  by_cases p : t<653
  · apply light_cone
    intro j _ r
    unfold sensor at r
    rw [g.base _ (by omega),h.base _ (by omega)]
  have e := (launched g).same (launched h) (t:=t-653) (by omega) (by omega)
  rw [start,start,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show 653+(t-653)=t by omega] at e
  exact e

theorem alarm (g : Present x supply i) (k : Nat) :
    run x (monitor k) sensor=false ↔ stops i ∧ deadline i≤k := by
  rw [monitor,run_add,←empty]
  have h := signal (ready g k)
  unfold period at h
  rw [h]
  simp

theorem high (g : Present x supply i) (u : ¬stops i) (k : Nat) :
    run x (monitor k) sensor=true := by
  cases e : run x (monitor k) sensor with
  | true => rfl
  | false => exact False.elim (u ((alarm g k).mp e).1)

theorem trace (g : Present x supply i) (h : Present v supply a) (u : ¬stops a)
    (t : Nat) : run x t sensor≠run v t sensor ↔
      stops i ∧ ∃k,deadline i≤k ∧ t=monitor k := by
  by_cases q : ∃k,t=monitor k
  · obtain ⟨k,rfl⟩ := q
    rw [high h u,ne_eq,Bool.not_eq_true,alarm g]
    unfold monitor
    constructor
    · intro b;exact ⟨b.1,k,b.2,rfl⟩
    rintro ⟨b,j,l,e⟩
    exact ⟨b,by omega⟩
  have e : ¬(stops i ∧ ∃k,deadline i≤k ∧ t=monitor k) := by
    rintro ⟨_,k,_,b⟩
    exact q ⟨k,b⟩
  rw [iff_false_intro e,iff_false]
  intro ne;apply ne
  let k := t/period
  let w := t%period
  have b : t=period*k+w := (Nat.div_add_mod _ _).symm
  have d : w≠1343 := by intro p;apply q;exact ⟨k,by rw [b,p];rfl⟩
  rw [b,run_add,run_add v]
  exact other (ready g k) (ready h k) (by unfold w period;omega) d

theorem first (g : Present x supply i) (h : Present v supply a) (u : ¬stops a)
    (s : stops i) :
    run x (monitor (deadline i)) sensor=false ∧
    run v (monitor (deadline i)) sensor=true ∧
    ∀t,t<monitor (deadline i) → run x t sensor=run v t sensor := by
  refine ⟨(alarm g _).mpr ⟨s,Nat.le_refl _⟩,high h u _,?_⟩
  intro t l
  apply Classical.byContradiction
  intro r
  obtain ⟨_,k,b,e⟩ := (trace g h u t).mp r
  unfold monitor at *
  omega

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Count
