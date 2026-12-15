import Rule30.TransitFetchKnown

/-!
Emit one word at any offset in a finite instruction stream.
No state of the receiving cells is assumed at the start of the word.
-/
namespace Rule30.Transit.Fetch

def block (w : Nat → Nat) (len t : Nat) :=
  (w (t/len)).testBit (t%len)

namespace Masks

def run (v : Nat) (b : Bool) : Nat → Masks
  | 0 => ⟨0,0⟩
  | i+1 => (run v b i).next (b ^^ v.testBit i)

def has (s : Masks) (j : Nat) (v : Bool) :=
  (if v then s.high else s.low).testBit j

variable {x : Row} {s : Masks} {t j : Nat} {b : Bool}

theorem read (h : s.Align x t) (g : s.has j b=true) : lane x t (j+3)=b := by
  cases b
  · exact (h j).2 g
  exact (h j).1 g

variable {u : Nat → Bool} {d k n v : Nat}

theorem emit (h : Ready x (prep (lead u)) k)
    (f : ∀ i, i<n → u (d+i)=v.testBit i) (l : 2*(d+n+3)≤k) :
    (run v (x (-2)) n).Align x (d+n+3) := by
  induction n with
  | zero => exact empty _ _
  | succ n ih =>
    have p := input h (by omega : 2*(d+n+3)≤k)
    have q := ih (fun i g => f i (by omega)) (by omega)
    rw [f n (by omega)] at p
    rw [run,show d+(n+1)+3=d+n+3+1 by omega]
    exact step q p.1 p.2

end Masks
end Rule30.Transit.Fetch
