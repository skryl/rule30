import Rule30.QuickLifetimeSampleGate

/-!
Every return feeds a fresh sample into a NOR with the stored bit.
The result governs the exact report count and timing. An edit of
the result at tick 24 selects the storage path for the next return.
-/
namespace Rule30.Quick.Seven.Sampler
open Lifetime (InBox change storeBit)

def Ready (v : Bool) (u : Row) := ∃ x, InBox x (front v 0) ∧ u=row x
def Tail (w : Bool) (u : Row) := ∃ x, InBox x (rear w 0) ∧ u=frame 24 x
def sample (u : Row) := run u 19 10
def result (u : Row) := nor (u 7) (sample u)

variable {v w : Bool} {u : Row} {x : Nat}

theorem checked (h : InBox x (front v 0)) (d : Nat) (l : d≤24) :
    InBox (word x d) (front v d) ∧ run (row x) d=frame d (word x d) := by
  induction d with
  | zero => exact ⟨h,(start _).symm⟩
  | succ d ih =>
    have a := ih (by omega)
    have b := front_step a.1 l
    refine ⟨b.2,?_⟩
    rw [run,a.2,tick b.1 (by omega)]
    rfl

theorem data (h : Ready v u) : u 7=v ∧ u 9=v := by
  obtain ⟨x,p,rfl⟩ := h
  exact (observe p (by decide)).1 rfl

theorem read (h : Ready v u) : Gate (run u 19) v (sample u) ∧
    ∀ b, Gate (poke (run u 19) b) v b := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨a,b⟩ := checked p 19 (by decide)
  have e : Eligible v (word x 19) := (observe a (by decide)).2.1 rfl
  rw [sample,b]
  exact ⟨natural e,sense e⟩

theorem computed (h : Ready v u) :
    run u 20 8=v ∧ run u 22 7=result u ∧
    (Life.late.fires (run u 22) ↔ result u=true) ∧ run u 24 7=result u := by
  have a := (read h).1
  unfold Gate at a
  rw [←run_add,←run_add,←run_add] at a
  rw [result,(data h).1]
  exact a

theorem early (h : Ready v u) (d : Nat) (l : d<24) :
    Life.late.fires (run u d) ↔ d=22 ∧ result u=true := by
  by_cases e : d=22
  · rw [e,and_iff_right rfl]
    exact (computed h).2.2.1
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨a,b⟩ := checked p d (by omega)
  rw [b,late_fires,(observe a (by omega)).2.2]
  simp [e]

private theorem adjust (r : Decade.Rail) (x : Nat) (w : Bool) :
    change (Decade.packed r x) w=Decade.packed r (storeBit x w) := by
  funext j
  by_cases neg : j≤0
  · rw [change,if_neg (by omega),Decade.packed,Decade.packed,if_pos neg,if_pos neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [change,Decade.east,Decade.east,Lifetime.stored_bit]
  split <;> split <;> first |rfl|omega

theorem select (h : Ready v u) (b : Bool) : Tail b (change (run u 24) b) := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨a,e⟩ := checked p 24 (by decide)
  rw [e]
  exact ⟨_,merge a b,adjust _ _ _⟩

theorem stock (h : Ready v u) : Tail (result u) (run u 24) := by
  have q := select h (result u)
  have e : change (run u 24) (result u)=run u 24 := by
    funext j
    rw [change]
    split
    · next v => rw [v,(computed h).2.2.2]
    rfl
  rw [e] at q
  exact q

def mark (b : Bool) := if b then 28 else 13

theorem route (h : Tail w u) (d : Nat) (l : d≤30) :
    ∃ x, InBox x (rear w d) ∧ run u d=frame (24+d) x := by
  induction d with
  | zero => exact h
  | succ d ih =>
    obtain ⟨y,p,g⟩ := ih (by omega)
    have b := rear_step p l
    refine ⟨_,b.2,?_⟩
    rw [run,g,tick b.1 (by omega)]
    rfl

theorem report (h : Tail w u) (d : Nat) (l : d<30) :
    Life.late.fires (run u d) ↔ d=mark w := by
  obtain ⟨x,a,b⟩ := route h d (by omega)
  rw [b,late_fires]
  exact rear_signal a l

theorem restore (h : Tail w u) : Ready w (run u 30) := by
  obtain ⟨x,a,b⟩ := route h 30 (by decide)
  rw [rear_end] at a
  exact ⟨_,a,b⟩

theorem next (h : Ready v u) : Ready (result u) (run u 54) := by
  rw [show 54=24+30 by decide,run_add (t:=24)]
  exact restore (stock h)

theorem signal (h : Ready v u) (d : Nat) (l : d<54) :
    Life.late.fires (run u d) ↔
      ((d=22 ∨ d=52) ∧ result u=true) ∨ (d=37 ∧ result u=false) := by
  by_cases s : d<24
  · rw [early h d s]
    cases result u <;>simp <;>omega
  have p := report (stock h) (d-24) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at p
  rw [p]
  cases result u <;>simp [mark] <;>omega

end Rule30.Quick.Seven.Sampler
