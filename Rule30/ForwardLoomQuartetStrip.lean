import Rule30.ForwardLoomQuartetTable

/-! If the four-site alarm stays silent, the entire eleven-cell
strip is forced onto an eleven-cycle after a bounded transient. -/
namespace Rule30.ForwardLoom.Quartet
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (word_next)

/-- The alarm needs a single simultaneous observation of these
four ordinary cells. -/
def alarm (x : Row) :=
  (x (-11)=false ∧ x (-8)=false) ∨
  (x (-11)=false ∧ x (-7)=false) ∨
  (x (-8)=false ∧ x (-1)=false) ∨
  (x (-11)=true ∧ x (-8)=true ∧ x (-1)=true)

def strip (x : Row) (t : Nat) := word (run x t) (-11) 11

theorem small (x : Row) (t : Nat) : strip x t<2048 := short ..

theorem literal (x : Row) (t : Nat) : quiet (strip x t)=true ↔ ¬alarm (run x t) := by
  rw [quiet,strip]
  simp only [word_bit _ _ (show 0<11 by decide),word_bit _ _ (show 3<11 by decide),
    word_bit _ _ (show 4<11 by decide),word_bit _ _ (show 10<11 by decide)]
  rw [alarm,show (-11:Int)+↑(0:Nat)= -11 by decide,show (-11:Int)+↑(3:Nat)= -8 by decide,
    show (-11:Int)+↑(4:Nat)= -7 by decide,show (-11:Int)+↑(10:Nat)= -1 by decide]
  cases run x t (-11) <;> cases run x t (-8) <;> cases run x t (-7) <;>
    cases run x t (-1) <;> decide

theorem edge (x : Row) (t : Nat) : valid (strip x t) (strip x (t+1))=true := by
  let y := run x t
  have a := checked ⟨word y (-11) 12,short ..⟩
  have c : word y (-11) 12%2048=word y (-11) 11 := crop ..
  have q := word_next y (-12) 11
  rw [show (-12:Int)+1= -11 by decide] at q
  dsimp only at a
  rw [c,Bool.and_eq_true] at a
  rw [strip,strip,run]
  change valid (word y (-11) 11) (word (step y) (-11) 11)=true
  rw [q]
  cases y (-12)
  · exact a.1
  exact a.2

variable {x : Row} {s e t u : Nat}

private theorem law {v w : Nat} (a : valid v w=true) (b : quiet v=true) (c : quiet w=true) :
    (rank v=47 ∨ rank v%2=0 ∨ rank w<rank v) ∧
    (rank w=47 ∨ rank w%2=1 ∨ rank v<rank w) ∧
    (rank v≠47 ∨ rank w≠47 ∨ next v=w) := by
  simpa [valid,b,c,and_assoc,or_assoc] using a

def clean (x : Row) (s e : Nat) := ∀ t,s≤t → t≤e → ¬alarm (run x t)

theorem depth (h : clean x s e) (d : Nat) (b : d≤47) (l : s+d≤t) (r : t+d≤e) :
    d≤rank (strip x t) := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    cases t with
    | zero => omega
    | succ t =>
      have c (j : Nat) (v : s≤j) (w : j≤e) := (literal _ _).mpr (h j v w)
      have p := (law (edge x t) (c _ (by omega) (by omega)) (c _ (by omega) (by omega))).2.1
      have q := (law (edge x (t+1)) (c _ (by omega) (by omega)) (c _ (by omega) (by omega))).1
      have f := ih (t:=t) (by omega) (by omega) (by omega)
      have g := ih (t:=t+1+1) (by omega) (by omega) (by omega)
      omega

theorem live (h : clean x s e) (l : s+47≤t) (r : t+47≤e) : rank (strip x t)=47 :=
  Nat.le_antisymm (bound ⟨_,small x t⟩) (depth h 47 (by decide) l r)

theorem travel (h : clean x s e) (l : s+47≤t) (r : t+u+47≤e) :
    strip x (t+u)=follow (strip x t) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have c (j : Nat) (v : s≤j) (w : j≤e) := (literal _ _).mpr (h j v w)
    have f := (law (edge x (t+u)) (c _ (by omega) (by omega)) (c _ (by omega) (by omega))).2.2
    rw [Nat.add_succ,follow,←ih (by omega)]
    exact (f.resolve_left (not_not_intro (live h (by omega) (by omega))) |>.resolve_left
      (not_not_intro (live h (by omega) (by omega)))).symm

theorem forced (h : clean x s e) (l : s+47≤t) (r : t+58≤e) :
    strip x (t+11)=strip x t := by
  rw [travel h l (by omega)]
  exact period ⟨_,small _ _⟩ (live h l (by omega))

end Rule30.ForwardLoom.Quartet
