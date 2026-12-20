import Rule30.GridRevisitPatchDrive
import Rule30.TransitPostCode

/-!
A fixed-time physical interface to an arbitrary fresh digit. The finite
block strictly between target and returning patch encodes the lower
bits. The target and the entire half-line to its west are unrestricted.
The code closes under one period and every unedited return is a valid
input. Varying two lower logical bits in a fixed context changes the
target's one-period toggle by an AND up to polarity.
-/
namespace Rule30.Grid.Revisit.Meter.Patch.Clock
open Ruler (frame)
open Arithmetic (Tape Agree)
open Transit.Post (decode)
open Transit.Lag (lookup branch)

variable {x y z : Row} {l r j : Int} {p n : Nat}

theorem above (h : ∀k,j<k → y k=z k) (t : Nat) :
    ∀k,j<k → frame y t k=frame z t k :=
  fun _ u => Ruler.same (a:=j+1) (fun i v => h i (by omega)) t _ (by omega)

theorem toggle (h : ∀k,j<k → y k=z k) (t : Nat) :
    frame y t j=(y j ^^ (z j ^^ frame z t j)) := by
  by_cases e : y j=z j
  · have a : ∀k,j≤k → y k=z k := by
      intro k u
      rcases show k=j ∨ j<k by omega with rfl|l
      · exact e
      exact h k l
    rw [Ruler.same a t j (by omega),e,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have g := (Ruler.front (show Rightmost y z j from ⟨e,h⟩) t).1
  exact (by decide : ∀a b c d : Bool,a≠b → c≠d → c=(a ^^ (b ^^ d))) _ _ _ _ e g

variable (c : Clock x l r p)

noncomputable def index (c : Clock x l r p) (n : Nat) (w : Tape) := decode (c.bank 0) w n

noncomputable def code (c : Clock x l r p) (n : Nat) (w : Tape) :=
  frame x (p*c.index n w)

def HasCode (c : Clock x l r p) (n : Nat) (w : Tape) (y : Row) :=
  ∀k, c.ray n<k → y k=c.code n w k

noncomputable def load (c : Clock x l r p) (n : Nat) (w : Tape) (y : Row) : Row :=
  fun j => if c.ray n<j then c.code n w j else y j

noncomputable def next (c : Clock x l r p) := Transit.Lag.advance (c.bank 0)
noncomputable def control (c : Clock x l r p) := lookup (c.bank 0) (c.bank 0)

theorem loaded (n : Nat) (w : Tape) (y : Row) : c.HasCode n w (c.load n w y) :=
  fun _ u => if_pos u

theorem unchanged (n : Nat) (w : Tape) (y : Row) (j : Int) (u : j≤c.ray n) :
    c.load n w y j=y j := if_neg (by omega)

theorem patch (n : Nat) (w : Tape) (y : Row) (j : Int) (u : l≤j) :
    c.load n w y j=x j := by
  have h := c.fresh n
  rw [c.loaded n w y j (by omega),code]
  simpa only [Nat.add_zero,Ruler.origin] using c.returns (c.index n w) 0 j u

theorem strict {i : Nat} (e : i<n) : c.ray n<c.ray i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : i=n
    · rw [b];exact c.farther n
    have := c.farther n
    have := ih (by omega)
    omega

theorem read {w : Tape} (h : c.HasCode n w y) {i : Nat} (e : i<n) : y (c.ray i)=w i := by
  rw [h _ (c.strict e),code]
  simpa only [bank,Nat.add_zero] using decode.reads (c.digital 0) w n i e

theorem matched {w : Tape} {b : Nat} (e : Agree n (c.bank 0 b) w) :
    c.HasCode n w (frame x (p*b)) := by
  have d : c.index n w=b%2^n := by
    rw [index,←decode.same _ e,decode.current (c.digital 0)]
  intro j u
  rw [code,d]
  have q := c.restored n (b/2^n) (p*(b%2^n)) j u
  rw [Nat.mul_assoc,Nat.add_comm,←Nat.mul_add,Nat.mod_add_div] at q
  exact q

theorem unedited (n b : Nat) : c.HasCode n (c.bank 0 b) (frame x (p*b)) :=
  c.matched (fun _ _ => rfl)

theorem closes {w : Tape} (h : c.HasCode n w y) : c.HasCode n (c.next w) (frame y p) := by
  have e : Agree n (c.bank 0 (c.index n w)) w := decode.reads (c.digital 0) _ _
  have g : Agree n (c.bank 0 (c.index n w+1)) (c.next w) := by
    rw [←Transit.Lag.advance.follows (c.digital 0)]
    exact (Transit.Lag.advance.unit _).preserve e
  intro j u
  rw [above h p j u,code,←Ruler.add,←Nat.mul_succ]
  exact c.matched g j u

theorem executes {w : Tape} (h : c.HasCode n w y) :
    frame y p (c.ray n)=(y (c.ray n) ^^ c.control n w) := by
  have e : Agree n (c.bank 0 (c.index n w)) w := decode.reads (c.digital 0) _ _
  rw [toggle h,control,←lookup.low _ _ _ _ _ e,lookup.toggles (c.digital 0) (c.digital 0),
      Capture.Relation.delta,bank,bank,Nat.add_zero,Nat.add_zero,code,←Ruler.add,Nat.mul_succ]

theorem programmable {a b : Nat} (q : a<b) (g : b<n) :
    ∃aux l r z, ∀u v y,
      let w := branch aux a b u v
      let seed := c.load n w y
      frame seed p (c.ray n)=(y (c.ray n) ^^ (z ^^ ((u ^^ l) && (v ^^ r)))) ∧
      c.HasCode n (c.next w) (frame seed p) := by
  obtain ⟨aux,l,r,z,f⟩ := Transit.Lag.gate (lookup.odd (c.digital 0) (c.digital 0) n) q g
  refine ⟨aux,l,r,z,fun u v y => ⟨?_,c.closes (c.loaded _ _ _)⟩⟩
  rw [c.executes (c.loaded _ _ _),c.unchanged _ _ _ _ (by omega),control,f u v]

end Rule30.Grid.Revisit.Meter.Patch.Clock
