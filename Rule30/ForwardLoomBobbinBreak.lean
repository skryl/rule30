import Rule30.ForwardLoomBobbinFollow

/-! The stationary oscillator and both alarms after a single
change on a generated word. These characterizations quantify
over all ordinary times, including windows straddling the edit. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Holly.Home.Nine

def times (d r t : Nat) := ∃k,halt d≤k ∧ t=base d r+(stride*k+952)
def drops (d r t : Nat) := ∃k,halt d≤k ∧ t=base d r+(stride*k+1438)

variable {x y : Row} {d l : Nat}

theorem late (a : l≤pads d) (r t : Nat) (h : times d r t) : pin d r l<t := by
  obtain ⟨k,e,q⟩ := h
  unfold halt last span at e
  unfold pin atPin stride span at *
  omega

theorem Ready.stays (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (j : Nat) (q : l≤j) (u : j≤pads d) :
    test x d r l (pin d r j) 7=true ∧ run x (pin d r j) 7=false := by
  have h := g.follows r a (span d+j) (by omega)
  rw [Bobbin.lap,early (by decide) (by unfold span;omega)] at h
  exact ⟨(h.word 7 (by decide)).symm,(g.exchange r u).1⟩

theorem Ready.column (g : Ready x d .x) (h : Ready y d .w) (r : Nat) (a : l≤pads d)
    (t : Nat) :
    test x d r l (base d r+t) sensor=run y t sensor := by
  by_cases e : t<atPin d l
  · rw [test,if_pos (by unfold pin;omega),run_add]
    apply Decidable.byContradiction
    intro z
    obtain ⟨k,b,u⟩ := (h.loss (g.reset r) (Or.inl rfl) t).mp (Ne.symm z)
    rw [vacant,terminal] at u
    unfold halt last span at u
    unfold atPin stride span at *
    omega
  rw [test,if_neg (by unfold pin;omega),
    show base d r+t-pin d r l=t-atPin d l by unfold pin;omega,
    Seven.commonTrace (g.exchange r a).2 (h.raised a),←run_add,Nat.add_sub_of_le (by omega)]

theorem Ready.failures (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (t : Nat) : test x d r l t sensor≠run x t sensor ↔ drops d r t := by
  by_cases e : t<base d r
  · rw [test,if_pos (by unfold pin;omega)]
    exact iff_of_false (by simp) (by rintro ⟨k,_,b⟩;omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have h := starts d .w
  rw [g.column h r a,run_add x,(h.loss (g.reset r) (Or.inl rfl) s),missing,drops]
  simp [vacant,terminal,and_comm]

theorem Ready.spatial (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (t : Nat) : detector.fires (test x d r l t) ↔ times d r t := by
  by_cases e : t<pin d r l
  · rw [test,if_pos e]
    exact iff_of_false (g.live (Or.inl rfl) _).2 (fun q => by have := late a r t q;omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have h := starts d .w
  rw [later,Seven.commonDetector (g.exchange r a).2 (h.raised a),←run_add,(h.trigger _).2,
    times,pin,Nat.add_assoc]
  simp

theorem Ready.vertical (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (t : Nat) : Bobbin.vertical (test x d r l) t ↔ times d r t := by
  by_cases e : t<base d r
  · apply iff_of_false _ (by rintro ⟨k,_,b⟩;omega)
    intro h
    apply (g.live (Or.inl rfl) t).1
    intro u q
    have z : test x d r l (t+u) sensor=run x (t+u) sensor :=
      Decidable.byContradiction fun b => by
        obtain ⟨k,w,m⟩ := (g.failures r a (t+u)).mp b
        unfold halt last span at w
        unfold stride at m
        omega
    exact z.symm.trans (h u q)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have h := starts d .w
  have z : Bobbin.vertical (test x d r l) (base d r+s) ↔ found (board d .w) s := by
    unfold Bobbin.vertical found
    have b (u : Nat) : test x d r l (base d r+s+u) sensor=run (board d .w) (s+u) sensor := by
      rw [Nat.add_assoc,g.column h r a]
    simp only [b]
  rw [z,(h.trigger s).1,times]
  simp

end Rule30.ForwardLoom.Bobbin
