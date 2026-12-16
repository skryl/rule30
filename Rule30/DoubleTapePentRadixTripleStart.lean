import Rule30.DoubleTapePentRadixTripleCarry

/-! Starting at a cell contact gives an ordinary unmodified run.
A return within 16,780 ticks rules out all earlier alarms, even for
temporal tests whose windows straddle the first station visit. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Station

variable {x : Row} {p : Program} {i : Value} {n d : Nat}

theorem Ready.before (g : Ready (run x d) p n i) (l : d≤16780)
    {t : Nat} (h : t<d) : ¬found x t := by
  intro a
  let v := d+965-t
  have b : t+v=d+965 := by unfold v;omega
  apply conflict (label i) (d:=v) (by omega)
  · intro j
    rw [←a _ (by omega),←Nat.add_assoc,b,Nat.add_assoc,run_add _ d]
    exact g.hears 0 _ (by omega)
  intro r
  rw [←a _ (by omega),show t+(v-63)=d+902 by omega,run_add _ d]
  exact g.round.blank

theorem Ready.shifted (g : Ready (run x d) p n i) (l : d≤16780) (t : Nat) :
    (found x t ↔ ∃r,t=d+anchor r ∧ state (maps p) n i r=4) ∧
    (detector.fires (run x t) ↔ ∃r,t=d+anchor r ∧ state (maps p) n i r=4) := by
  by_cases h : t<d
  · have z : ¬∃r,t=d+anchor r ∧ state (maps p) n i r=4 := by
      rintro ⟨r,e,_⟩
      omega
    exact ⟨iff_of_false (g.before l h) z,iff_of_false (fun q => g.before l h (confirmed q)) z⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have e : found x (d+s) ↔ found (run x d) s := by
    simp only [found,Nat.add_assoc,run_add x d]
  simp only [e,run_add x d,g.vertical,g.spatial,Nat.add_left_cancel_iff,and_self]

end Rule30.HiddenTile.Holly.Home.Radix.Station

namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
open Hub (replace)

def Alarm (x : Row) (d : Nat) := ∀t,
  (found x t ↔ ∃j,t=d+period*j) ∧ (detector.fires (run x t) ↔ ∃j,t=d+period*j)
def Quiet (x : Row) := ∀t,¬found x t ∧ ¬detector.fires (run x t)

theorem onward (n r : Nat) (i : Value) :
    value rules n i (r+1)=value rules (n+1) (advance (rules n) i) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [value_succ,ih,value_succ,show n+(r+1)=n+1+r by omega]

theorem stopped (n r : Nat) : value rules n 4 r=4 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [value_succ,ih,rules];split <;> rfl

theorem lost (m r : Nat) : value rules (base m+1) 0 r=4 ↔ 1≤r := by
  cases r with
  | zero => rw [value_zero];decide
  | succ r =>
    rw [onward,phase1]
    exact iff_of_true (stopped _ r) (by omega)

theorem late (m r : Nat) : value rules (base m+1) 2 r=4 ↔ 2≤r := by
  cases r with
  | zero => rw [value_zero];decide
  | succ r =>
    rw [onward,phase1]
    change value rules (base m+2) 0 r=4 ↔ 2≤r+1
    cases r with
    | zero => rw [value_zero];decide
    | succ r =>
      rw [onward,phase2]
      exact iff_of_true (stopped _ r) (by omega)

variable {x : Row} {i : Value} {n m d l : Nat}

theorem schedule (g : Ready (run x d) rules n i) (a : d≤16780)
    (v : ∀r,value rules n i r=4 ↔ l≤r) : Alarm x (d+anchor l) := by
  intro t
  have q : (∃r,t=d+anchor r ∧ state (Station.maps (stream rules)) n i r=4) ↔
      ∃j,t=d+anchor l+period*j := by
    constructor
    · rintro ⟨r,e,u⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ((v r).mp u)
      exact ⟨j,by unfold anchor at *;rw [Nat.mul_add] at e;omega⟩
    rintro ⟨j,e⟩
    exact ⟨l+j,by unfold anchor at *;rw [Nat.mul_add];omega,(v _).mpr (by omega)⟩
  have h := Station.Ready.shifted g a t
  exact ⟨h.1.trans q,h.2.trans q⟩

theorem Live.quiet (g : Live x) (r : Nat) : Quiet (run x r) := by
  intro t
  have a := Loaded.report g (r+t)
  have no : ¬found x (r+t) := by
    intro h
    obtain ⟨k,_,f⟩ := a.1.mp h
    simp [empty] at f
  have b : ¬found (run x r) t := by
    intro h
    apply no
    simp only [found,Nat.add_assoc,run_add x r]
    exact h
  exact ⟨b,fun u => b (confirmed u)⟩

theorem Alarm.first {t : Nat} (g : Alarm x t) :
    found x t ∧ detector.fires (run x t) ∧
    ∀s,s<t → ¬found x s ∧ ¬detector.fires (run x s) := by
  refine ⟨(g t).1.mpr ⟨0,rfl⟩,(g t).2.mpr ⟨0,rfl⟩,?_⟩
  intro s l
  have h : ¬∃j,s=t+period*j := by rintro ⟨j,e⟩;omega
  exact ⟨fun a => h ((g s).1.mp a),fun a => h ((g s).2.mp a)⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
