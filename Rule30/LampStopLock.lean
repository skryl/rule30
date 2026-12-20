import Rule30.LampStopGate

/-!
On an ordinary row an 01 pair in physical order keeps the head travelling
east forever. This also gives a uniform comparison for the other two
generated pairs. Both comparisons start at the actual pass boundary.
-/
namespace Rule30.LampStop
open Packet Quick.Seven.Library.Steer Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false

/-- Order here and below is increasing physical position. -/
def Locked (x : Row) (j : Int) := x (j+30)=false ∧ x (j+31)=true

/-- Used on comparison copies only. -/
def shut (x : Row) (j : Int) : Row :=
  fun i => if i=j+30 then false else if i=j+31 then true else x i

variable {x y : Row} {j : Int} {w : Nat}

theorem locked (h : Ready x j w) (e : Locked x j) : Present x j true := by
  have a : Has x (j+↑(30:Nat)) 2 2 := by
    intro i l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [show j+↑(30:Nat)+↑(0:Nat)=j+30 by omega,e.1]
      decide
    rw [show j+↑(30:Nat)+↑(1:Nat)=j+31 by omega,e.2]
    decide
  exact ⟨h.head.rail,h.head.word.append a⟩

theorem closed (h : Ready x j w) : Present (shut x j) j true := by
  have a : Has (shut x j) j 30 cruise := by
    intro i hi
    rw [shut,if_neg (by omega),if_neg (by omega),h.head.word _ hi]
  have b : Has (shut x j) (j+↑(30:Nat)) 2 2 := by
    intro i l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [shut,if_pos (by omega)]
      decide
    rw [shut,if_neg (by omega),if_pos (by omega)]
    decide
  refine ⟨?_,a.append b⟩
  intro i hi
  rw [shut,if_neg (by omega),if_neg (by omega),h.head.rail i hi]

theorem kept (h : Present x j true) (k : Nat) :
    Locked (run x (11*k)) (j+↑k) := by
  have r := h.repeat k
  simp only [dur,move,↓reduceIte,Int.one_mul] at r
  exact ⟨(r.window 30 (by decide)).symm, (r.window 31 (by decide)).symm⟩

theorem shield (h : Present x j true) (far : 19≤j) (t : Nat) (i : Int) (l : i≤0) :
    run x t i=run (wall j) t i := by
  have r := h.repeat (t/11)
  simp only [dur,move,↓reduceIte,Int.one_mul] at r
  have e := r.shield (t%11) i (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at e
  rw [e,run_wall,wall,wall,base,base]
  congr 2
  omega

theorem silent (h : Present x j true) (far : 19≤j) : ¬heard x := by
  rintro ⟨t,e⟩
  apply plateQuiet j t
  unfold matchAt at e
  rwa [shield h far _ _ (by decide),shield h far _ _ (by decide),
    shield h far _ _ (by decide)] at e

/-- A comparison changes one copy of one freshly written bit. Every
other site, including the rest of the growing memory, is untouched. -/
def Restore (x : Row) (j : Int) (p : Int) : Prop :=
  let y := run x 11
  (p=j+31 ∨ p=j+32) ∧
  shut y (j+1) p ≠ y p ∧
  (∀ i, i≠p → shut y (j+1) i=y i) ∧
  (shut y (j+1) p=run x 10 p ∨
    (shut y (j+1) p=run x 9 p ∧ run x 10 p=y p))

theorem restore (h : Ready x j w) (miss : trigger w=false)
    (can : heard (run x 11)) (far : 19≤j) :
    ∃ p, Restore x j p := by
  have h' := h.next miss
  rcases fresh h miss with a|⟨a,b,c⟩|⟨a,b,c,d⟩
  · exact False.elim ((silent (locked h' (by
      rw [Locked,show j+1+30=j+31 by omega,show j+1+31=j+32 by omega]
      exact a)) (by omega)) can)
  · refine ⟨j+31,.inl rfl,?_,?_,.inl ?_⟩
    · rw [shut,if_pos (by omega),a]
      decide
    · intro i hi
      rw [shut,if_neg (by omega)]
      split
      · next e => rw [show i=j+32 by omega,b]
      rfl
    rw [shut,if_pos (by omega),c]
  refine ⟨j+32,.inr rfl,?_,?_,.inr ⟨?_,?_⟩⟩
  · rw [shut,if_neg (by omega),if_pos (by omega),b]
    decide
  · intro i hi
    rw [shut,if_neg (show i≠j+1+31 by omega)]
    split
    · next e => rw [show i=j+31 by omega,a]
    rfl
  · rw [shut,if_neg (by omega),if_pos (by omega),c]
  rw [d,b]

end Rule30.LampStop
