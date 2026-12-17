import Rule30.QuickJumpLayout
import Rule30.LampRenewResult

/-!
A common 21-tick boundary program sends the two incoming words to
different origins of the same eight-tick processor. No branch of this
program inspects either input. When the last known bit of a prefix is
one, the OR in Rule 30 protects that site from its unknown neighbour.
-/
namespace Rule30.Quick.LampRelay

open Seven.Jump (front)

set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

def station (p : Bool) := if p then 13 else 6

def control : Decade.Schedule := fun t =>
  ((0x13a7b0:Nat).testBit t,(0x2b0df:Nat).testBit t)

def part (p : Bool) (t : Nat) := Decade.word (front p) control t

def known (p : Bool) : Nat → Nat
  | 0 => 25
  | t+1 =>
    let k := known p t
    if (part p t).testBit (k-1) then k else k-1

abbrev FrontSix (p : Bool) (z : Nat) :=
  ∀ i : Fin 6, z.testBit i.val=wall 0 (station p-1-i.val)

abbrev Frame (p : Bool) (z : Nat) :=
  ∀ i : Fin (station p), z.testBit i.val=wall 0 (station p-1-i.val)

abbrev Entry (p : Bool) (z : Nat) :=
  Frame p z ∧ Ready (z >>> station p) ∧
    (z >>> station p).testBit 0=(!p) ∧ (z >>> station p).testBit 2=(!p)

private theorem table : ∀ p : Bool,
    (∀ i : Fin 21,
      6≤known p i.val ∧
      ((control i.val).1 || (part p i.val).testBit 0)=
        ((control i.val).1 || (control i.val).2) ∧
      ∀ q : Bool, ¬FrontSix q (part p i.val)) ∧
    station p+4≤known p 21 ∧ Entry p (part p 21) := by decide +kernel

private theorem hold {x y k : Nat} (h : Agree x y k) (c : Bool) :
    Agree (Watched.tick c x) (Watched.tick c y)
      (if y.testBit (k-1) then k else k-1) := by
  cases k with
  | zero => intro i hi;split at hi <;> omega
  | succ k =>
    have f := h.tick c
    intro i hi
    by_cases l : i<k
    · exact f i l
    split at hi
    · next e =>
        rw [show i=k by omega]
        rw [Nat.add_sub_cancel] at e
        cases k with
        | zero =>
          rw [Watched.tick_zero,Watched.tick_zero,h 0 (by decide),e]
          simp [localRule]
        | succ j =>
          rw [Watched.tick_next,Watched.tick_next,h j (by omega),h _ (by omega),e]
          simp [localRule]
    omega

variable {x : Nat} {p : Bool}

theorem track (h : Agree x (front p) 25) (t : Nat) :
    Agree (Decade.word x control t) (part p t) (known p t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact hold ih _

theorem accepts (h : Agree x (front p) 25) : Decade.Accepts x control 21 := by
  intro t l
  obtain ⟨k,e,_⟩ := (table p).1 ⟨t,l⟩
  unfold Decade.Matches
  rw [track h t 0 (Nat.lt_of_lt_of_le (by decide) k)]
  exact e

theorem absent (h : Agree x (front p) 25) (t : Nat) (l : t<21) (q : Bool) :
    ¬FrontSix q (Decade.word x control t) := by
  obtain ⟨k,_,a⟩ := (table p).1 ⟨t,l⟩
  intro e
  apply a q
  intro i
  exact (track h t i.val (Nat.lt_of_lt_of_le i.isLt k)).symm.trans (e i)

theorem routed (h : Agree x (front p) 25) : Entry p (Decade.word x control 21) := by
  obtain ⟨k,f,r,a,b⟩ := (table p).2
  have d := track h 21
  have e (i : Nat) (l : i<4) :
      (Decade.word x control 21 >>> station p).testBit i=
      (part p 21 >>> station p).testBit i := by
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,d _ (by omega)]
  refine ⟨fun i => (d _ (by omega)).trans (f i),?_,(e 0 (by decide)).trans a,
    (e 2 (by decide)).trans b⟩
  unfold Ready
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide)]
  exact r

end Rule30.Quick.LampRelay
