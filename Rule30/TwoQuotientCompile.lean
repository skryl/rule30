import Rule30.TwoQuotientLabels

/-!
Finite code generation, instruction-for-instruction. The only
magnitude-varying data at a command boundary is X. The generated
table and the entry label are independent of its initial value.
-/
namespace Rule30.Two.Quotient

structure Alphabet (Q : Type) where
  list : List Q
  all : ∀ q, q∈list

def finite (k : Nat) : Alphabet (Fin k) where
  list := List.ofFn id
  all q := List.mem_ofFn.mpr ⟨q,rfl⟩

variable {Q : Type} (alphabet : Alphabet Q) (p : Program Q)

def layout := alphabet.list.flatMap (block p)

theorem appears (j : Site Q) : j∈layout alphabet p ↔ fits p j := by
  rw [layout,List.mem_flatMap]
  constructor
  · rintro ⟨q,_,a⟩
    exact safe p _ a
  intro f
  obtain ⟨q,h⟩ := contains f
  exact ⟨q,alphabet.all _,h⟩

theorem closed : Assemble.Closed (code p) (layout alphabet p) := by
  intro c a
  rw [appears] at a ⊢
  exact legal c a

theorem entry (s : State Q) : (start s).pc∈layout alphabet p :=
  (appears _ _ _).mpr (basic p s.1)

variable [DecidableEq Q]

def table : Ray.Table (layout alphabet p).length := Assemble.table (code p) (layout alphabet p)
def initial (s : State Q) := Assemble.state (layout alphabet p) (start s)

theorem command (s : State Q) :
    iterateSource (step (table alphabet p)) (initial alphabet p s) (cost p s)=
      initial alphabet p (next p s) := by
  have g := ((closed alphabet p).run (entry alphabet p s) (cost p s)).2
  have a := advance p s
  unfold Runs at a
  rw [a] at g
  exact g

theorem compiled (s : State Q) (n : Nat) :
    iterateSource (step (table alphabet p)) (initial alphabet p s) (clock p s n)=
      initial alphabet p (iterateSource (next p) s n) := by
  have g := ((closed alphabet p).run (entry alphabet p s) (clock p s n)).2
  have a := trajectory p s n
  unfold Runs at a
  rw [a] at g
  exact g

theorem boundary (s : State Q) (n : Nat) :
    let c := iterateSource (step (table alphabet p)) (initial alphabet p s) (clock p s n)
    c.x=(iterateSource (next p) s n).2 ∧ c.y=0 ∧
      (stopped (table alphabet p) c ↔ done p (iterateSource (next p) s n)) := by
  rw [compiled]
  exact ⟨rfl,rfl,(Assemble.stop (entry alphabet p _) _).trans (stop _ _)⟩

theorem correct (s : State Q) :
    Halts (next p) (done p) s ↔
      Halts (step (table alphabet p)) (stopped (table alphabet p)) (initial alphabet p s) :=
  (equivalent p s).trans ((closed alphabet p).equivalent (entry alphabet p s))

end Rule30.Two.Quotient
