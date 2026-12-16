import Rule30.ForwardLoomRetryFirst

/-! An explicit unbounded delay on one periodic receiver. It opens
at the drain position once every n+6 laps from the start. This gives
a live, silent contact at the first opening, many missed empty copies
and successful reception at every later opening. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly.Home.Nine

def gap (d n : Nat) := span d*(n+6)
def wheel (d n : Nat) : Gate := fun k => decide (k%gap d n=d)
def second (d n : Nat) := gap d n+d

theorem wide (d n : Nat) : d<gap d n := by
  have l := Nat.mul_le_mul_left (span d) (show 1≤n+6 by omega)
  unfold gap span pads at *
  omega

theorem wheel.loop (d n : Nat) : Loop (wheel d n) (gap d n) := by
  refine ⟨by have := wide d n;omega,fun k => ?_⟩
  rw [wheel,wheel,Nat.add_mod_right]

theorem wheel.firstOpen (d n : Nat) : wheel d n d=true := by
  rw [wheel,Nat.mod_eq_of_lt (wide d n),decide_eq_true_eq]

theorem wheel.opens (d n r : Nat) : wheel d n (d+gap d n*r)=true := by
  rw [(wheel.loop d n).multiple,wheel.firstOpen]

theorem wheel.drain (d n k : Nat) (a : wheel d n k=true) : op d k=.drain := by
  rw [wheel,decide_eq_true_eq] at a
  have e := Nat.mod_add_div k (gap d n)
  rw [a,gap,Nat.mul_assoc] at e
  rw [op,←e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold span pads;omega),
    task,if_neg (by unfold pads;omega),if_pos rfl]

theorem waitLength (d n : Nat) : second d n=halt d+span d*n+pads d := by
  unfold second gap halt last span
  rw [Nat.mul_add]
  omega

theorem wheel.next (d n : Nat) : Next (wheel d n) (halt d) (second d n) := by
  refine ⟨by rw [waitLength];omega,?_,fun k l b => ?_⟩
  · rw [second,Nat.add_comm,(wheel.loop d n).2,wheel.firstOpen]
  rw [wheel,decide_eq_false_iff_not]
  intro e
  by_cases u : k<gap d n
  · rw [Nat.mod_eq_of_lt u] at e
    unfold halt last at l
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  unfold second at b
  have := wide d n
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at e
  omega

variable {x : Row} {d n : Nat}

theorem Loaded.delay (g : Loaded x d (wheel d n) .w) :
    run x (stride*d+952) sensor=false ∧ ¬packet (run x (stride*d)) ∧
    First x (stride*second d n+952) ∧
    ∀m,m<span d*n+pads d → Missed x (halt d+m) := by
  have a := g.first (wheel.next d n)
  refine ⟨by rw [(g.gate d).1,wheel.firstOpen];rfl,?_,a.1,fun m l => ?_⟩
  · rw [g.sends,vacant,terminal]
    unfold halt last
    omega
  exact a.2 _ (by omega) (by rw [waitLength];omega)

theorem Loaded.every (g : Loaded x d (wheel d n) .w) (r : Nat) :
    accepts x (second d n+gap d n*r) ∧
    detector.fires (run x (stride*(second d n+gap d n*r)+952)) := by
  have l : halt d≤second d n+gap d n*r := by rw [waitLength];omega
  have a := (wheel.loop d n).multiple (second d n) r
  rw [(wheel.next d n).2.1] at a
  rw [g.receipt,vacant,terminal,(g.again l).2]
  exact ⟨⟨a,l⟩,a⟩

end Rule30.ForwardLoom.Retry
