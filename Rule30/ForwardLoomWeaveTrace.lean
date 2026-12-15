import Rule30.ForwardLoomWeaveTransit

/-! The traveling pulse in an arbitrarily long stream. The first
disagreement from the idle pair occurs at the accumulated delay. -/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)

theorem width_add (as bs : List Block) :
    width (as++bs)=width as+width bs := by
  induction as <;> simp_all [width,Nat.add_assoc]

theorem offset_add (as bs : List Block) :
    offset (as++bs)=offset as+offset bs := by
  induction as <;> simp_all [offset,Nat.add_assoc]

theorem time_add (as bs : List Block) (s : Bool) :
    time (as++bs) s=time as s+time bs (state as s) := by
  induction as generalizing s with
  | nil => simp [time,state]
  | cons b as ih => rw [List.cons_append,time,time,state,ih,Nat.add_assoc]

theorem state_add (as bs : List Block) (s : Bool) :
    state (as++bs) s=state bs (state as s) := by
  induction as generalizing s with
  | nil => simp [state]
  | cons b as ih => rw [List.cons_append,state,state,ih]

variable {x : Row} {j : Int} {as bs : List Block} {s : Bool}

theorem Hot.cross (h : Hot x j s (as++bs)) :
    Hot (frame x (time as s)) (j-↑(width as)) (state as s) bs := by
  induction as generalizing x j s with
  | nil => simpa only [time,width,state,Ruler.origin,Int.natCast_zero,Int.sub_zero] using h
  | cons b as ih =>
    rw [List.cons_append] at h
    have z := ih h.step
    rw [time,width,state,Ruler.add,show j-↑(span b+width as)=j-↑(span b)-↑(width as) by omega]
    exact z

theorem Hot.idle (h : Hot x j s bs) {t : Nat} (u : t<time bs s) :
    Strip (frame x t) (j-↑(width bs)) 2 (pair (phase s+offset bs+t)) := by
  induction bs generalizing x j t s with
  | nil => simp [time] at u
  | cons b bs ih =>
    by_cases e : t<delay b s
    · exact h.bottom e
    rw [time] at u
    have w := ih h.step (t:=t-delay b s) (by omega)
    have := align b s
    rw [←Ruler.add,show delay b s+(t-delay b s)=t by omega,
      show j-↑(span b)-↑(width bs)=j-↑(span b+width bs) by omega] at w
    rw [width,offset,pair,show (phase s+(skew b+offset bs)+t)%34=
      (phase (shift b s)+offset bs+(t-delay b s))%34 by omega]
    exact w

theorem Hot.arrive (h : Hot x j s bs) :
    pulse (frame x (time bs s)) (j-↑(width bs)) (state bs s) := by
  rw [← List.append_nil bs] at h
  exact h.cross.2

theorem live (s : Bool) :
    (tip s).testBit 0=false ∧ (pair (phase s)).testBit 0=true := by
  cases s <;> decide

theorem Hot.first (h : Hot x j s bs) :
    (∀ t, t<time bs s → frame x t (j-↑(width bs))=(pair (phase s+offset bs+t)).testBit 0) ∧
    frame x (time bs s) (j-↑(width bs))=false ∧
    (pair (phase s+offset bs+time bs s)).testBit 0=true := by
  refine ⟨fun t ht => ?_,?_,?_⟩
  · simpa only [Int.natCast_zero,Int.add_zero] using h.idle ht 0 (by decide)
  · simpa only [Int.natCast_zero,Int.add_zero] using
      (h.arrive 0 (by decide)).trans (live _).1
  · rw [pair,phase_time]
    exact (live _).2

end Rule30.ForwardLoom.Weave
