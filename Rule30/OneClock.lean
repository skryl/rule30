import Rule30.OneStream

/-!
The clock has P/2 positions. After the fixed P-row prelude, every
pair of successive rows receives the very same transition. The index
in 'run' only enumerates the input, and is never passed to 'feed'.
-/
namespace Rule30.One
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)

structure Device (p : Target) where
  clock : Fin (unit p.prog)
  state : State p

variable (p : Target)

def place (n : Nat) : Fin (unit p.prog) :=
  ⟨n%unit p.prog,Nat.mod_lt _ (by have := min_unit p.prog;omega)⟩

def initial : Device p := ⟨place p 0,boot p⟩

def feed (a : Device p) (x y : Line) : Device p :=
  ⟨place p (a.clock.val+1),consume (decide (a.clock.val=0)) x y a.state⟩

def run (L : Film) : Nat → Device p
  | 0 => initial p
  | n+1 => feed p (run L n) (L (tick p n)) (L (tick p n+1))

theorem run_eq (L : Film) (n : Nat) :
    run p L n=⟨place p n,machine p L n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : place p ((place p n).val+1)=place p (n+1) := Fin.ext (Nat.mod_add_mod ..)
    rw [run,ih,feed]
    simp only [h,consume_eq]
    rfl

/-- Exact on all framed physical inputs. The device is passive.
Its one unbounded counter and the row delimiters are external. -/
theorem exact_signal (w : Word) (L : Film) (h : Framed (row p w) L) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ n, (run p L n).state.mode=.hit := by
  rw [correct p w L h]
  exact exists_congr fun n => by rw [run_eq]

end Rule30.One
