import Rule30.SelectorLiteral

/-!
On one orbit every satisfied product shortens the arrival time by
one pulse. Neither the delay nor the carry is externally supplied
between terms. The launch pad gives every input a common age-eight
phase, including the first input.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

variable {α : Type}
abbrev Terms (α : Type) := List (Product α)

def series (v : α → Bool) : Terms α → Tape → Tape
  | [],s => s
  | a::p,s => factors v a (reset (series v p s))

def saved (v : α → Bool) : Terms α → Nat
  | [] => 0
  | a::p => (agrees v a).toNat+saved v p

def budget : Terms α → Nat
  | [] => 0
  | a::p => pulses a.length+budget p

def span : Terms α → Nat
  | [] => 0
  | a::p => lengthOf a.length+span p

theorem count (v : α → Bool) (p : Terms α) (hn : 2≤n) (h : Running x n i true)
    (m : drop x n=series v p s) :
    ∃r, r+saved v p=i+budget p ∧
      Running x (n+span p) r true ∧ drop x (n+span p)=s := by
  induction p generalizing n i with
  | nil => exact ⟨i,rfl,h,m⟩
  | cons a p ih =>
    rw [series] at m
    obtain ⟨q,u,g,t⟩ := term v a hn h m
    obtain ⟨r,e,l,w⟩ := ih (by omega) g t
    rw [saved,budget,span,←Nat.add_assoc n]
    exact ⟨r,by omega,l,w⟩

theorem rectangle (p : Terms α) (k : Nat) (same : ∀a∈p,a.length=k) :
    span p=lengthOf k*p.length ∧ budget p=pulses k*p.length := by
  induction p with
  | nil => simp [span,budget]
  | cons a p ih =>
    have e := ih (fun b h => same b (List.mem_cons_of_mem _ h))
    simp only [span,budget,same a List.mem_cons_self,e.1,e.2,List.length_cons,
      Nat.mul_succ,Nat.add_comm, and_self]

def pad (s : Tape) := Rec.concat (Field.head true).testBit 16 (Write.slot false s)
def mount (v : α → Bool) (p : Terms α) (s : Tape) := pad (series v p s)

theorem init (s : Tape) : Running (pad s) 168 8 true ∧ drop (pad s) 168=s := by
  have t : Window (pad s) 0 (14+2) (Field.head true).testBit := by
    intro r hr
    rw [Nat.zero_add]
    exact if_pos hr
  have h : Running (pad s) 16 0 true := ⟨rfl,⟨Live.fits_ok t (by decide +kernel)⟩⟩
  have g : drop (pad s) 16=Write.slot false s := Rec.tail _ _ _
  exact run_credit (by decide) h g

theorem transfer (v : α → Bool) (p : Terms α) (s : Tape) :
    ∃r, r+saved v p=8+budget p ∧
      Running (mount v p s) (168+span p) r true ∧ drop (mount v p s) (168+span p)=s := by
  obtain ⟨h,e⟩ := init (series v p s)
  exact count _ _ (by decide) h e

end Rule30.Selector
