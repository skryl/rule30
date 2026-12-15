import Rule30.TwoExpandSignalBell

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

def endpoint : Bool → Mode
  | true => .flip
  | false => .set

def final : Bool → Nat
  | true => 0x8e4d85b35725c9d538f6d69c6e3e68e0e1f5c0e41f5f9d9c227374254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | false => 0x8e4d85b35725c9d538f6d69c6e3e68e0e1f5c0e41f5f9d9c227374254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1

def prior : Mode → Bool → Nat
  | .hold,true => 0x14b991b5580deb5632cc4cae8a18e69cbf99e351b05f7dae2120d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,false => 0x28fa0ca1d6b4ab88fe7abcb31b9078f23429b704918d1e8e91e0d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .flip,true => 0xe43c42fd56379bd548a2822d92e5738e30c4b5d2ed98e3ef4e0b74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,false => 0x4946b22eb7bc2bd14326b628afc5ad585dc8ffd80257299582bb74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .set,true => 0xe43c42fd56379bd548a2822d92e5738e30c4b5d2ed98e3ef4e0b74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,false => 0x4946b22eb7bc2bd14326b628afc5ad585dc8ffd80257299582bb74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1

def checked (c : Check) (z d s : Nat) :=
  c 384 z=true ∧ tests z 0=false ∧ dark (cycle z) 1 (d-1)=true ∧ clear z 0 s d=true

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem penultimate (a : Mode) (e : Bool) :
    checked (command a (command (endpoint e) destCheck)) (prior a e) (cmd a).ticks 0 := by
  unfold checked
  cases a <;> cases e <;> decide +kernel

theorem last (e : Bool) : checked (command (endpoint e) destCheck) (final e) 177 177 := by
  unfold checked
  cases e <;> decide +kernel

theorem inside (a d c : Mode) : clear (word a d c) 0 0 (cmd a).ticks=true := by
  cases a <;> cases d <;> cases c <;> decide +kernel

theorem quiet {a d c : Mode} (h : Live x 0 b (tape a d c y))
    (t : Nat) (l : t<(cmd a).ticks) : ¬bell.fires (run x t) := by
  have g := verify a d c
  simp only [valid,Bool.and_eq_true] at g
  have p (i : Nat) (f : i<384) : x (-↑i)=(word a d c).testBit i := by
    rw [check_ok a d c y _ _ g.1.1 i f,←h.left i,Int.zero_sub]
  intro u
  have := restrict p (inside a d c) l (by cases a <;> decide) u
  omega

theorem test_end {c : Check} {t d s : Nat} (e : Live x 0 b y) (p : Sound c y)
    (u : checked c z d s) (l : t<d) (w : d≤179) :
    ¬alarm.fires (run x t) ∧ (bell.fires (run x t) → t+34=s ∨ t+17=s) := by
  have a (i : Nat) (f : i<384) : x (-↑i)=z.testBit i := by
    rw [p _ _ u.1 i f,←e.left i,Int.zero_sub]
  refine ⟨?_,restrict a u.2.2.2 l w⟩
  rw [only_start a u.2.2.1 w l,u.2.1]
  simp

end Stop

end Rule30.Two.Expand.Signal
