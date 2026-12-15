import Rule30.ForwardLoomScaleCold

/-!
If the measured pulse has at least 612 ticks left after the cutoff,
the 24 cells ending at the fixed site cannot be the marker suffix.
The proof uses the idle prefix, the local light cone and the exact
arrival time. It needs no assumption about the cells beyond the pin.
-/
namespace Rule30.ForwardLoom.Scale
open HiddenTile Weave
open Ruler (frame)

variable {x y : Row} {bs : List Block} {p t : Nat} {q j : Int} {s : Bool}

theorem congruent (h : Cold x j p bs)
    (e : ∀ i, j-↑(width bs)≤i → i<j → x i=y i) : Cold y j p bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    rw [width] at e
    constructor
    · intro i hi
      rw [←e _ (by omega) (by omega),h.1 _ hi]
    exact ih h.2 fun i l u => e i (by omega) (by omega)

theorem shadow (h : Cold x j p bs) (t : Nat) :
    ∃ z, Cold z j (p+t) bs ∧ ∀ i : Int, i+2*↑t<j → frame x t i=z i := by
  induction t with
  | zero =>
    rw [Ruler.origin,Nat.add_zero]
    exact ⟨x,h,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨z,c,g⟩ := ih
    let w : Row := fun i => if i<j then z i else (pair (p+t)).testBit (i-j).toNat
    have a : Cold (frame w 0) j (p+t) bs := by
      rw [Ruler.origin]
      exact congruent c fun i _ hi => by simp only [w,if_pos hi]
    have d : Strip (frame w 0) j 2 (pair (p+t)) := by
      intro i _
      rw [Ruler.origin,show w (j+↑i)=(pair (p+t)).testBit i by
        simp only [w,if_neg (by omega : ¬j+↑i<j)];congr 1;omega]
    rw [←Nat.add_assoc]
    refine ⟨frame w 1,a.step d,?_⟩
    intro i hi
    rw [advance,show (1:Nat)=0+1 by decide,advance,Ruler.origin,
      g _ (by omega),g _ (by omega),g _ (by omega)]
    simp only [w,if_pos (by omega : i<j),if_pos (by omega : i+1<j),if_pos (by omega : i+2<j)]

theorem slower (b : Block) (s : Bool) :
    delay b s≤span b ∧ 2*delay b s<span b+1224 := by
  cases b <;> cases s <;> decide

theorem enough (bs : List Block) (s : Bool) : time bs s≤width bs := by
  induction bs generalizing s with
  | nil => exact Nat.le_refl 0
  | cons b bs ih => exact Nat.add_le_add (slower b s).1 (ih (shift b s))

theorem approach (h : Hot x j s bs) (a : j-↑(width bs)≤q-23)
    (l : q+↑t+612≤j-↑(width bs)+↑(time bs s)) : ¬Strip (frame x t) (q-23) 24 key := by
  induction bs generalizing x j t s with
  | nil => rw [time] at l;omega
  | cons b bs ih =>
    rw [width] at a
    rw [width,time] at l
    by_cases w : delay b s≤t
    · have z := ih h.step (t:=t-delay b s) (by omega) (by omega)
      rw [←Ruler.add,show delay b s+(t-delay b s)=t by omega] at z
      exact z
    by_cases e : q<j-↑(span b)
    · obtain ⟨c,r⟩ := h.enter
      have v := (transit b s r).1
      exact noKey (c.wait (t:=t) fun k u => v k (by omega)) e (by omega)
    have := enough bs (shift b s)
    have := (slower b s).2
    have g : q+2*↑t<j := by omega
    obtain ⟨z,c,f⟩ := shadow h.1 t
    intro y
    apply noKey c (q:=q) (by omega) (by rw [width];omega)
    intro i hi
    rw [←f _ (by omega),y i hi]

theorem approach_pin (h : Loaded x j bs) (v : x (j+957)=s)
    (a : j-↑(width bs)≤q-23) (u : q<j)
    (l : q+↑t+612≤j-↑(width bs)+↑(duration bs s)) :
    ¬Strip (frame x t) (q-23) 24 key := by
  by_cases e : t<wait s
  · have f := (run_port s (h.entry v)).1
    exact noKey (h.1.wait (t:=t) fun r hr => f r (by omega)) u a
  rw [duration] at l
  have z := approach (h.launch v) (t:=t-wait s) a (by omega)
  rw [←Ruler.add,show wait s+(t-wait s)=t by omega] at z
  exact z

end Rule30.ForwardLoom.Scale
