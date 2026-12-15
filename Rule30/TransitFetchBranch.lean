import Rule30.TransitFetchReuse

/-!
Equality of two operand streams controls a whole independently
chosen instruction stream. Only the current flag is needed by
the physical branch. A separate replacement law isolates that
dependence without any intervention in the autonomous theorem.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)

def compare (m l : Nat) (u v : Nat → Bool) (p q : Script) : Job :=
  ⟨m,l,equal u v,p,q⟩

variable {u v : Nat → Bool} {p q : Script} {m l i : Nat} {x y : Row}

theorem branch (h : (compare m l u v p q).Runs x) :
    launch x (2*m) (-2)=true ↔ x (-2)=true ∧ ∀ j<m, u j=v j := by
  have a : launch x (2*m) (-2)=flags (equal u v) (x (-2)) m := h.2.1
  rw [a,compared]

theorem Ready.ext {z : Nat → Bool} {k : Nat}
    (h : Ready x z k) (a : ∀ j : Int, j< -2 → x j=y j) : Ready y z k := by
  intro i l
  rw [← h i l]
  apply light_cone
  intro j _ g
  exact (a _ (by unfold cell at g;omega)).symm

theorem redirect (r : Job) (h : Holds x r.bits r.length)
    (c : ∀ j : Int, j< -2 → launch x (2*r.tests) j=y j)
    (g : i<r.size) :
    Executes y i (select r.low r.high (y (-2)) i) := by
  have a := (r.tail h.ready (Nat.le_refl _)).ext c
  exact execute a (by unfold issue delay;omega)

def invert (y : Row) : Row := fun j => if j= -2 then !y j else y j

theorem changed (r : Job) (h : Holds x r.bits r.length) (g : i<r.size) :
    let z := launch x (2*r.tests)
    Executes z i (select r.low r.high (z (-2)) i) ∧
      Executes (invert z) i (select r.low r.high (!z (-2)) i) := by
  let z := launch x (2*r.tests)
  have a := redirect (y:=z) r h (fun _ _ => rfl) g
  have b := redirect (y:=invert z) r h (fun j l => by
    rw [invert,if_neg (by omega)]) g
  rw [show invert z (-2)=(!z (-2)) by simp [invert]] at b
  exact ⟨a,b⟩

end Rule30.Transit.Fetch
