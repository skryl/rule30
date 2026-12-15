import Rule30.HiddenTileMastState

/-! The memory persists even under later replacements on the right.
The comparison with such replacements is a robustness property.
Actual simulation uses only the ordinary trajectory. -/
namespace Rule30.HiddenTile.Mast
open Center.Reverse (word)
open Acorn (Reads)

variable {x y : Row} {b : Bool} {p t n : Nat}

theorem State.replace (a : State b x p) (g : ∀ i,i<↑(width b) → y i=x i) :
    State b y p := by
  refine ⟨?_,?_⟩
  · intro i
    have v : 0<width b := by cases b <;> decide
    rw [g _ (by omega),a.1]
  have m : Reads y (width b) (word x 0 (width b)) := by
    intro i l
    rw [g _ (by omega),Center.word_bit _ _ l,Int.zero_add]
  rw [m.value,Nat.mod_eq_of_lt (Center.Reverse.short ..)]
  exact a.2

theorem State.robust (a : State b x 0) (v : Nat → Row)
    (start : ∀ i,i<↑(width b) → v 0 i=x i)
    (later : ∀ k i,i<↑(width b) → v (k+1) i=step (v k) i)
    (k : Nat) : State b (v k) (k%14) ∧
      (detector.fires (v k) ↔ b=true ∧ k%14=9) := by
  have e : State b (v k) (k%14) := by
    induction k with
    | zero => exact a.replace start
    | succ k ih =>
      rw [show (k+1)%14=(k%14+1)%14 by omega]
      exact (ih.next (by omega)).replace (later k)
  exact ⟨e,e.hit (by omega)⟩

/-- Read the stored bit at one absolute site every fourteen ticks. -/
theorem State.value (a : State b x 0) : x 0=b := by
  have h := a.2
  simp only [member,Bool.and_eq_true,beq_iff_eq] at h
  have e := congrArg (fun z : Nat => z.testBit 0) h.1
  dsimp only at e
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by cases b <;> decide),
    Bool.true_and,Center.word_bit _ _ (by cases b <;> decide)] at e
  rw [show ((0:Int)+↑(0:Nat))=0 by decide] at e
  rw [e]
  cases b <;> decide

theorem State.readback (a : State b x 0) (k : Nat) : run x (14*k) 0=b := by
  have g := a.after (14*k)
  rw [show 14*k%14=0 by omega] at g
  exact g.value

def Stored (b : Bool) (x : Row) (n : Nat) :=
  (∀ t,t<n → ¬detector.fires (run x t)) ∧ State b (run x n) 0

theorem Stored.reports (g : Stored b x n) (t : Nat) :
    detector.fires (run x t) ↔ b=true ∧ ∃ k,t=n+9+14*k := by
  by_cases h : t<n
  · exact iff_of_false (g.1 t h) (by rintro ⟨_,k,e⟩;omega)
  have e := g.2.reports (t-n)
  rw [←run_add,show n+(t-n)=t by omega] at e
  rw [e]
  constructor
  · rintro ⟨c,l⟩
    exact ⟨c,(t-n)/14,by omega⟩
  rintro ⟨c,k,s⟩
  exact ⟨c,by omega⟩

theorem Stored.eventually (g : Stored b x n) :
    detector.eventually x ↔ b=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((g.reports t).mp h).1
  intro h
  exact ⟨n+9,(g.reports _).mpr ⟨h,0,rfl⟩⟩

end Rule30.HiddenTile.Mast
