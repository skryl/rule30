import Rule30.PentaTollSwiftWakeClosed

/-!
A received carry changes the next operand pair to 00. That pair
launches a stationary alarm. Every alarm, including the first one,
is characterized at all ticks by the single-column sparse pattern.
The same classification holds for a fixed spatial plate.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Closed
open Rule30.Two.Feedback
open Chart (Pair)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {x : Row} {s : Pair}

def bell (k : Nat) := 69537*k+11235
def offset (s : Pair) := (3-value .three s)%3

theorem zero (s : Pair) :
    addr (next .three s)=2 ↔ value .three s=0 := by
  obtain ⟨q,b⟩ := s
  cases q <;> cases b <;> decide +kernel

theorem state (h : Ready x .three s) (k : Nat) :
    states .three s (k+1)=2 ↔ value .three (pairAt x k)=0 := by
  rw [states,digitsAt,zero,h.read]

theorem detected (h : Ready x .three s) (t : Nat) :
    Toll.sparse (run x) t ↔ ∃ k,t=bell k ∧ value .three (pairAt x k)=0 := by
  rw [((Toll.Ready.screen h (carries .three s))).taps]
  simp only [state h]
  rfl

theorem plate (h : Ready x .three s) (t : Nat) :
    Toll.plate.fires (run x t) ↔ Toll.sparse (run x) t := by
  rw [Toll.Ready.spatial h (carries .three s) t,(Toll.Ready.screen h (carries .three s)).taps]

theorem report (h : Ready x .three s) (k : Nat) :
    Toll.sparse (run x) (bell k) ↔ value .three (pairAt x k)=0 := by
  rw [detected h]
  constructor
  · rintro ⟨j,e,g⟩
    rw [show k=j by unfold bell at e;omega]
    exact g
  exact fun g => ⟨k,rfl,g⟩

theorem contact (h : Ready x .three s) (k : Nat) :
    Toll.sparse (run x) (bell k) ↔ run x (69537*k+4) 3=true := by
  rw [report h,(h.gates k).2.2.2.2,pairAt]
  exact (show ∀ a b : Bool, value .three (a,b)=0 ↔ (!a && !b)=true by decide) _ _

theorem reset (h : Ready x .three s) (k : Nat) :
    run x (69537*k+1) 2=true ↔ pairAt x (k+1)=(false,false) := by
  rw [(h.gates k).2.2.1,h.step,pairAt]
  exact (show ∀ a b : Bool, (a && b)=true ↔ next .three (a,b)=(false,false) by decide) _ _

/-- The carry contact of this turn decides the next alarm. -/
theorem afterCarry (h : Ready x .three s) (k : Nat) :
    Toll.sparse (run x) (bell (k+1)) ↔ run x (69537*k+1) 2=true := by
  rw [report h,reset h]
  exact (show ∀ a b : Bool, value .three (a,b)=0 ↔ (a,b)=(false,false) by decide) _ _

theorem schedule (h : Ready x .three s) (t : Nat) :
    Toll.sparse (run x) t ↔ ∃ k,t=bell k ∧ k%3=offset s := by
  have a (k : Nat) : value .three (pairAt x k)=0 ↔ k%3=offset s := by
    rw [h.count,modulus,offset]
    have v : value .three s<3 := by
      obtain ⟨q,b⟩ := s
      cases q <;> cases b <;> decide
    omega
  simp only [detected h,a]

theorem first (h : Ready x .three s) :
    Toll.sparse (run x) (bell (offset s)) ∧
      ∀ t,t<bell (offset s) → ¬Toll.sparse (run x) t := by
  have a : offset s<3 := Nat.mod_lt _ (by decide)
  refine ⟨(schedule h _).mpr ⟨_,rfl,Nat.mod_eq_of_lt a⟩,?_⟩
  intro t l g
  obtain ⟨k,rfl,e⟩ := (schedule h t).mp g
  unfold bell at l
  omega

theorem recurring (h : Ready x .three s) (t : Nat) :
    ∃ u,t≤u ∧ u<t+208611 ∧ Toll.sparse (run x) u := by
  let k := offset s + 3*((t+208610-bell (offset s))/208611)
  refine ⟨bell k,?_,?_,(schedule h _).mpr ⟨k,rfl,?_⟩⟩ <;>
    have a : offset s<3 := Nat.mod_lt _ (by decide) <;>
    unfold k bell <;> omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Closed
