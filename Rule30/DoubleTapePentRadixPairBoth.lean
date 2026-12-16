import Rule30.DoubleTapePentRadixPairRestart

/-! Both writes may be altered on the same turn, 2,652 ticks apart.
This accounts for every observation window crossing either or both
interventions. No additional pulses can occur between the edits. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair.Cycle
open Seven (Seen splice)
open Hub (replace)

def between (x : Row) (k : Nat) (a b : Bool) :=
  replace (run (writeA (orbit x (4*k)) a) 2652) 518 b

def edit (x : Row) (k : Nat) (a b : Bool) (t : Nat) :=
  if t<period*(4*k)+68430 then editA x k a t
  else run (between x k a b) (t-(period*(4*k)+68430))

variable {x : Row} {k t : Nat} {a b : Bool}

theorem before (h : t<period*(4*k)+65778) : edit x k a b t=run x t := by
  rw [edit,if_pos (by omega),editA,splice,if_pos h]

theorem after (x : Row) (k : Nat) (a b : Bool) (s : Nat) :
    edit x k a b (period*(4*k+1)+s)=run (both (orbit x (4*k)) a b) s := by
  rw [edit,if_neg (by unfold period;omega),
    show period*(4*k+1)+s-(period*(4*k)+68430)=1107+s by unfold period;omega,
    run_add _ 1107]
  rfl

theorem Live.returned (g : Live x) (k : Nat) (a b : Bool) :
    Ready (both (orbit x (4*k)) a b) data (4*k+1) (bits false a b) :=
  ((g.ready k).both a b).1

theorem Live.early (g : Live x) (l : t<period*(4*k+1)) (h : Seen (edit x k a b) t) : False := by
  by_cases q : t+18080≤period*(4*k)+65778
  · apply (g.quiet t).1
    intro u e
    have r := h u e
    rwa [before (by omega)] at r
  by_cases no : anchor (4*k+1)≤t+17745
  · let v := anchor (4*k+1)-t
    have w : t+v=anchor (4*k+1) := by unfold v anchor;omega
    have s : 0<v := by unfold v anchor;omega
    have z := g.returned k a b
    apply conflict (label (bits false a b)) (d:=v) s
    · intro r
      rw [←h _ (by omega),←Nat.add_assoc,w,anchor,Nat.add_assoc,after]
      exact Station.Ready.hears z 0 _ (by omega)
    intro m
    rw [←h _ (by omega),show t+(v-63)=period*(4*k+1)+902 by unfold anchor at w;omega,after]
    exact (Station.Ready.round z).blank
  have u : anchor (4*k)≤t ∧ t≤anchor (4*k)+51791 ∧ t+326<period*(4*k)+65778 := by
    unfold anchor period at *
    omega
  have z := sync (label (value data 0 6 (4*k))) (t-anchor (4*k)) (by
    intro r
    have s := h (319+r.val) (by omega)
    rw [before (by omega)] at s
    rw [value,←Station.Ready.hears g (4*k) _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le u.1]
    exact s)
  exact (g.quiet (anchor (4*k))).1 ((Station.Ready.vertical g _).mpr
    ⟨4*k,rfl,distinct _ _ z.2⟩)

theorem Live.earlySpatial (g : Live x) (l : t<period*(4*k+1))
    (h : detector.fires (edit x k a b t)) : False := by
  by_cases q : t<period*(4*k)+68430
  · rw [edit,if_pos q] at h
    obtain ⟨r,e,_⟩ := ((g.firstWrite k a t).2.mp h)
    unfold anchor period at *
    omega
  rw [edit,if_neg q] at h
  apply g.early (a:=a) (b:=b) l
  intro s e
  rw [edit,if_neg (by omega),
    show t+s-(period*(4*k)+68430)=t-(period*(4*k)+68430)+s by omega]
  exact confirmed h s e

theorem Live.schedule (g : Live x) (k : Nat) (a b : Bool) :
    Schedule (edit x k a b) k a b := by
  intro t
  by_cases l : t<period*(4*k+1)
  · have w : ¬∃r,t=anchor (4*k+1+r) ∧ due a b r := by
      rintro ⟨r,e,_⟩
      unfold anchor period at *
      omega
    exact ⟨iff_of_false (g.early l) w,iff_of_false (g.earlySpatial l) w⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have u : Seen (edit x k a b) (period*(4*k+1)+s) ↔ found (both (orbit x (4*k)) a b) s := by
    simp only [Seen,found,Nat.add_assoc,after]
  have q := (g.returned k a b).report s
  have e : (∃r,s=anchor r ∧ value data (4*k+1) (bits false a b) r=4) ↔
      ∃r,period*(4*k+1)+s=anchor (4*k+1+r) ∧ due a b r := by
    apply exists_congr
    intro r
    rw [reportsAt,anchor,anchor,Nat.mul_add period (4*k+1),Nat.add_assoc,Nat.add_left_cancel_iff]
  rw [u,after]
  exact ⟨q.1.trans e,q.2.trans e⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair.Cycle
