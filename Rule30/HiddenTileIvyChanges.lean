import Rule30.HiddenTileIvyAfter

/-! Over fixed controls and continuation the entire physical
column depends on the state at only three sample positions. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older)
open Twig (Map Feed Strike state)

def differs (i a : Slot) (t : Nat) :=
  ((t=24483 ∨ t=24517) ∧ older i≠older a) ∨
    (t=24616 ∧ ((i==0)≠(a==0)))

variable {i a : Slot} {t : Nat} {m : Map} {r s : Nat → Row} {x y : Row}

theorem wave.diff (i a : Slot) (u : Nat) :
    wave i u≠wave a u ↔ differs i a (gate+u) := by
  have e : ∀x y z : Bool,(x ^^ y)≠(x ^^ z) ↔ y≠z := by decide
  rw [wave,wave,e]
  by_cases b : u=31
  · subst u; unfold differs;decide +revert
  by_cases c : u=65
  · subst u; unfold differs;decide +revert
  by_cases d : u=164
  · subst u; unfold differs;decide +revert
  exact iff_of_false (by simp [abnormal,beq_eq_false_iff_ne.mpr b,beq_eq_false_iff_ne.mpr c,beq_eq_false_iff_ne.mpr d]) (by unfold differs gate;omega)

theorem Round.diff (g : Round r i m y) (h : Round s a m y) (l : t<period) :
    r t probe≠s t probe ↔ differs i a t := by
  by_cases w : gate≤t ∧ t≤gate+horizon
  · rw [g.equal h l,if_pos w,h.equal g l,if_pos w,wave.diff,show gate+(t-gate)=t by omega]
  rw [g.equal h l,if_neg w]
  unfold gate horizon at w
  exact iff_of_false (by simp) (by unfold differs;omega)

def constant (m : Map) : Feed := fun _ => m
def Uniform (r : Nat → Row) (m : Map) (b : Nat → Slot) :=
  ∀k,∃v : Nat → Row,Round v (b k) m (supply (constant m) 0) ∧
    ∀t,t<period → r (period*k+t) probe=v t probe
def Clock (r : Nat → Row) (b : Nat → Slot) :=
  ∀q k t,t<period → (r (period*q+t) 0≠r (period*k+t) 0 ↔ differs (b q) (b k) t)

variable {b : Nat → Slot} {n k d j : Nat}

theorem constant.same (m : Map) (n : Nat) : supply (constant m) n=supply (constant m) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Repeats.same (f:=constant m) (n:=n) (p:=1) ⟨by decide,fun _ _ => rfl⟩).trans ih

theorem Aligned.home (g : Aligned x (constant m) n i) : Home x i m (supply (constant m) 0) := by
  have a := g.ready
  rw [constant.same] at a
  exact a

theorem Aligned.uniform (g : Aligned x (constant m) n i) :
    Uniform (run x) m (state (constant m) n i) := by
  intro k
  exact ⟨run (orbit x k),(g.after k).home.round,fun t _ => by rw [run_add,orbit]⟩

theorem Aligned.filtered (g : Aligned x (constant m) n i) (a : marked x k) (v : Strike d j) :
    Uniform (edit x k d j) m (updated (constant m) n i k) := by
  intro q
  rcases Nat.lt_trichotomy q k with p|rfl|p
  · have e : ∀u,u<period → edit x k d j (period*q+u)=run x (period*q+u) := by
      intro u l
      rw [edit,Alder.change,if_pos (by unfold period at *;omega)]
    obtain ⟨w,h,f⟩ := g.uniform q
    rw [updated,if_pos p]
    exact ⟨w,h,fun t l => by rw [e t l,f t l]⟩
  · have h := (g.after q).home
    rw [g.index a] at h
    rw [updated,if_neg (by omega),if_pos rfl]
    exact ⟨Twig.change (orbit x q) d j,h.changed v,fun t _ => by rw [edit.turn]⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤q by omega)
  rw [updated.after]
  obtain ⟨w,h,f⟩ := (g.restart a v).uniform u
  refine ⟨w,h,fun t l => ?_⟩
  rw [Nat.mul_add,Nat.add_assoc,edit.after _ _ _ _ _ v]
  exact f t l

end Rule30.HiddenTile.Ivy
