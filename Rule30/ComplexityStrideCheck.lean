import Rule30.ComplexityStride

/-!
A finite checker for periodic sequences of moving registers.
It compares all physical bits, including those at the open end.
-/
namespace Rule30.Complexity.Stride
set_option Elab.async false

structure Bank where
  width : Nat
  period : Nat
  words : List Nat

namespace Bank

def word (b : Bank) (j : Nat) := b.words[j%b.period]?.getD 0
def bits (b : Bank) (j : Nat) := (b.word j).testBit

def compare (f g : Frame) : Nat → Bool
  | 0 => true
  | i+1 => (f i == g i) && compare f g i

def test (b : Bank) (j : Nat) :=
  let q := extend b.width (b.bits j)
  guarded q && compare (advance q) (b.bits (j+1)) b.width

def Cycle (b : Bank) : Prop := ∀j : Fin b.period, b.test j.val=true

variable {b : Bank} {j i t : Nat} {x : Row} {u : Int}

theorem compared {f g : Frame} (e : compare f g j=true) (l : i<j) : f i=g i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [compare,Bool.and_eq_true,beq_iff_eq] at e
    by_cases h : i=j
    · exact h ▸ e.1
    exact ih e.2 (by omega)

theorem phase (b : Bank) (j : Nat) : b.bits (j%b.period)=b.bits j := by
  simp only [bits,word,Nat.mod_mod]

theorem turn (g : b.Cycle) (p : 0<b.period) (j : Nat) :
    Turn b.width (b.bits j) (b.bits (j+1)) := by
  have a := g ⟨j%b.period,Nat.mod_lt _ p⟩
  change b.test (j%b.period)=true at a
  have v : b.bits (j%b.period+1)=b.bits (j+1) := by
    unfold bits word
    rw [Nat.mod_add_mod]
  simp only [test,phase,v,Bool.and_eq_true] at a
  exact ⟨a.1,fun i h => compared a.2 h⟩

theorem continueFrom (g : b.Cycle) (p : 0<b.period)
    (z : loaded x u b.width (b.bits j)) (t : Nat) :
    loaded (run x (2*t)) (u-t) b.width (b.bits (j+t)) :=
  program (z:=fun i => b.bits (j+i)) (fun i => b.turn g p (j+i)) z t

theorem site (g : b.Cycle) (p : 0<b.period)
    (z : loaded x u b.width (b.bits j)) (t : Nat) (l : i<b.width) :
    run x (2*t) (u-t-i)=b.bits (j+t) i := by
  rw [continueFrom g p z t,extend,if_pos l]

theorem initial (g : b.Cycle) (p : 0<b.period) (j t : Nat) :
    loaded (run (seed b.width (b.bits j)) (2*t)) (-(t:Int)) b.width (b.bits (j+t)) := by
  simpa using continueFrom g p (start _ (b.bits j)) t

end Bank
end Rule30.Complexity.Stride
