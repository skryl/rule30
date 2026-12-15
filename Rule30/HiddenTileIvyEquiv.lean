import Rule30.HiddenTileIvyMount

/-! The new header preserves every stationary sample of any
ordinary installation, including across a single diagnostic
change at any occupied writer or child. -/
namespace Rule30.HiddenTile.Ivy.Literal
open Willow (Slot older newer)
open Twig (Feed Strike state Raw)

variable {x y : Row} {r s : Nat → Row} {i : Slot} {c : Nat → Slot}
  {d j k : Nat} {f : Feed}

theorem same (g : Schedule r f 0 c) (h : Schedule s f 0 c) (t : Nat) :
    r t probe=s t probe := by
  obtain ⟨a,v,w⟩ := g (t/period)
  obtain ⟨b,u,z⟩ := h (t/period)
  have e := Nat.mod_lt t (show 0<period by decide)
  have l := w _ e
  have p := z _ e
  rw [Nat.div_add_mod] at l p
  rw [l,p]
  exact Decidable.byContradiction (fun q => (by simp [differs] :
    ¬differs (c (t/period)) (c (t/period)) (t%period)) ((v.diff u e).mp q))

theorem Starts.occupied (g : Starts x f i) (k : Nat) :
    marked x k ↔ older (state f 0 i k)=true :=
  (Twig.raw (g.stage k).ready.window).2.2.2.2

theorem Starts.modified (g : Starts x f i) (a : marked x k) (v : Strike d j) :
    Round (Twig.change (orbit x k) d j) (Willow.pair false (newer (state f 0 i k)))
      (f k) (supply f (k+1)) := by
  have e := g.stage k
  have m : state f 0 i k=Willow.pair true (newer (state f 0 i k)) := by
    rw [←(g.occupied k).mp a,Twig.pair.restore]
  rw [m] at e
  exact e.edited v

theorem Starts.restart (g : Starts x f i) (a : marked x k) (v : Strike d j) :
    Aligned (Ivy.restart x k d j) f (k+1) (Twig.reset f 0 i k) := by
  rw [Ivy.restart,Nat.mul_succ,edit.turn,Twig.reset,Nat.zero_add]
  exact deliver (g.modified a v)

theorem Starts.filtered (g : Starts x f i) (a : marked x k) (v : Strike d j) :
    Schedule (edit x k d j) f 0 (updated f 0 i k) := by
  intro q
  rcases Nat.lt_trichotomy q k with z|rfl|z
  · obtain ⟨w,h,e⟩ := g.scheduled q
    rw [updated,if_pos z]
    refine ⟨w,h,fun t l => ?_⟩
    rw [edit,Alder.change,if_pos (by unfold period at *;omega),e t l]
  · rw [updated,if_neg (by omega),if_pos rfl,Nat.zero_add]
    exact ⟨Twig.change (orbit x q) d j,g.modified a v,fun t _ => by rw [edit.turn]⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤q by omega)
  rw [updated.after,Nat.zero_add,Nat.zero_add]
  obtain ⟨w,h,e⟩ := (g.restart a v).schedule u
  refine ⟨w,h,fun t l => ?_⟩
  rw [Nat.mul_add,Nat.add_assoc,edit.after _ _ _ _ _ v]
  exact e t l

theorem Mounted.same (g : Mounted x f i) (h : Ready y f i) (t : Nat) :
    run x t 0=run y t 0 := by
  rw [←trace,←trace]
  exact Literal.same (Starts.scheduled g) (Aligned.schedule h) t

theorem Mounted.raw (g : Mounted x f i) (k : Nat) :
    Raw (aperture x k) (older (state f 0 i k)) := Twig.raw (Starts.stage g k).ready.window

theorem Mounted.read (g : Mounted x f i) (k : Nat) :
    occupied x k ↔ older (state f 0 i k)=true := Starts.occupied g k

theorem Mounted.changed (g : Mounted x f i) (h : Ready y f i) (a : occupied x k)
    (v : Strike d j) (t : Nat) : veto x k d j t 0=veto y k d j t 0 := by
  have b := (h.read k).mpr ((g.read k).mp a)
  rw [←editedTrace,←editedTrace]
  exact Literal.same (Starts.filtered g (k:=k) a v) (Aligned.filteredSchedule h (k:=k) b v) t

end Rule30.HiddenTile.Ivy.Literal
