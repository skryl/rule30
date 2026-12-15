import Rule30.ForwardLoomWeaveScore

/-! Physical output and one-cell diagnostic for the phase counter. -/
namespace Rule30.ForwardLoom.Weave
open Ruler (frame)

def trials : Script → Nat
  | [] => 0
  | none::w => trials w
  | some _::w => 1+trials w

def date (w : Script) (s : Bool) := 1697+base w+34*score w s

def output (w : Script) (j : Int) := j-↑(width (closed w))

def low (w : Script) (t : Nat) := (pair (17+offset (closed w)+t)).testBit 0

def Arrival (x : Row) (j : Int) (w : Script) (t : Nat) :=
  (∀ u, u<t → run x u (output w j+↑u)=low w u) ∧
    run x t (output w j+↑t)=false ∧ low w t=true

theorem Arrival.unique {x : Row} {j : Int} {w : Script} {a b : Nat}
    (h : Arrival x j w a) (g : Arrival x j w b) : a=b := by
  rcases Nat.lt_trichotomy a b with e|e|e
  · have z := g.1 a e
    rw [h.2.1,h.2.2] at z
    contradiction
  · exact e
  have z := h.1 b e
  rw [g.2.1,g.2.2] at z
  contradiction

theorem reflected (w : Script) (s : Bool) : score w s+score w (!s)=trials w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => simpa [score,points,update,trials] using ih (!s)
    | some a =>
      have z := ih s
      have h : points (some a) s+points (some a) (!s)=1 := by
        cases a <;> cases s <;> decide
      rw [score,score,update,update,trials]
      omega

variable {x : Row} {j : Int} {s : Bool} {w u v : Script}

theorem Loaded.report (h : Loaded x j (closed w)) (e : x (j+957)=s) :
    Arrival x j w (date w s) := by
  rw [date,←(normalized w s).2]
  exact h.first e

theorem history (h : Loaded x j (closed (u++v))) (e : x (j+957)=s) :
    let t := base u+34*score u s+wait (value u s)
    run x t (j-↑(width (program u))+1+↑t)=!(value u s) := by
  have p := (prefix_bit h e).2 1 (by decide)
  have b (a : Bool) : (tip a).testBit 1=(!a) := by cases a <;> decide
  exact p.trans (b _)

def edit (x : Row) (j : Int) : Row := fun i => if i=j+957 then !(x i) else x i

theorem effect (x : Row) (j : Int) (w : Script) (s : Bool) (h : x (j+957)=s) :
    let y := place x j (closed w)
    Arrival y j w (date w s) ∧ Arrival (edit y j) j w (date w (!s)) ∧
      (date w s=date w (!s) ↔ 2*score w s=trials w) := by
  have E : edit (place x j (closed w)) j=place (edit x j) j (closed w) := by
    funext i
    by_cases a : i<j+957
    · rw [edit,if_neg (by omega),separate x (edit x j) _ _ a]
    rw [edit,upper _ _ _ (by omega),upper _ _ _ (by omega),edit]
  dsimp only
  rw [E]
  exact ⟨(loaded _ _ _).report (by rw [upper _ _ _ (by omega),h]),
    (loaded _ _ _).report (by rw [upper _ _ _ (by omega),edit,if_pos rfl,h]),
    by have := reflected w s;unfold date;omega⟩

end Rule30.ForwardLoom.Weave
