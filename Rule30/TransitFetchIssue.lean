import Rule30.TransitFetchTable

/-!
Choose either of two arbitrary streams using just the selector.
The same four consecutive physical cells at each issue contain
the raw instruction. Two ticks later the corresponding four
right-moving rays carry its output.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)

abbrev Script := Nat → Op
def stream (p q : Script) := block (fun i => word (p i) (q i)) delay
def issue (i : Nat) := delay*i+delay+3
def place (i : Nat) := atRay (issue i) offset
def select (p q : Script) (b : Bool) (i : Nat) := if b then q i else p i

def Executes (x : Row) (i : Nat) (a : Op) :=
  Port (frame x (issue i)) (place i) a ∧ Fired (frame x (issue i)) (place i) a

variable {x : Row} {k t i : Nat} {p q : Script}

theorem segment (z : Nat) (u : z<delay) (i : Nat) (p q : Script) :
    stream p q (delay*i+z)=(word (p i) (q i)).testBit z := by
  unfold stream block delay at *
  rw [show (44*i+z)/44=i by omega,show (44*i+z)%44=z by omega]

theorem display {s : Masks} {a : Op} (h : s.Align x t) (v : s.displays a=true) :
    Port (frame x t) (atRay t offset) a := by
  simp only [Masks.displays,Bool.and_eq_true] at v
  rcases v with ⟨⟨⟨⟨⟨⟨⟨a0,a1⟩,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩
  unfold Port offset atRay
  simp only [Int.add_assoc]
  exact ⟨Masks.read h a0,Masks.read h a1,Masks.read h a2,Masks.read h a3,
    Masks.read h a4,Masks.read h a5,Masks.read h a6,Masks.read h a7⟩

theorem execute (h : Ready x (prep (lead (stream p q))) k)
    (l : 2*issue i≤k) : Executes x i (select p q (x (-2)) i) := by
  have ok := Masks.emit (d:=delay*i) (n:=delay) h (fun _ u => segment _ u i p q) l
  have e := display ok (Masks.choice (p i) (q i) (x (-2)))
  exact ⟨e,applyGate e⟩

end Rule30.Transit.Fetch
