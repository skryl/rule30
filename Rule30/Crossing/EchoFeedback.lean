import Rule30.Crossing.EchoCircuit

/-!
A nonlinear feedback circuit. The next state is exactly the NAND
output and the bit at the adaptively selected second site. The second
site carries XOR. When c is true both components use the same NAND cell.

Changing just one selected cell at either visit changes every later
observed pair for as many rounds as desired. All the other commands,
including the entire remaining program, stay intact.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live.Feedback
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

def gate (s : Pair) : Pair := (Path.value s,s.1 ^^ s.2)

def row (s : Pair) := circuit gate s
def current (x : Row) := (second x 0,second x (site (x 4)))

def changeFirst (x : Row) := stage (onward x (!((raw x).2))) 12
def changeSecond (x : Row) := stage (onward (advance x) (!(raw x).1)) 11
def switch (s : Pair) : Pair := (!s.1,s.2)

variable {s : Pair} {x : Row}

theorem tails :
    ∃ a d : Nat, 0 < d ∧ ∀ s : Pair,
      (∀ i : Int, i ≤ -(a:Int) → row s (i-d) = row s i ∧ row s i = field (block gate) i) ∧
      (∀ i : Int, 13<i → row s i=false) := fixed_background gate

theorem pulse (z : State x s) : current x = gate s := by
  rw [current,z.bank.cells.2.2.2.2.1,z.late.1,carrier z,gate,Bool.xor_comm]

theorem sampled (s : Pair) (n : Nat) :
    let x := row s
    let k := 1950*n
    let j := -(1170:Int)*n
    let c := run x k (j+4)
    observe x (n+1) = (run x (k+5) (j+5),run x (k+5) (j+5+site c)) := by
  have z := ((running gate s).each n).2
  have p := pulse z
  rw [current,second,atLetter,stage,Connect.local_eq,←combine] at p
  have a : atSite (front (circuit gate s) (150*(13*n))) (-240*↑(13*n)) 4 =
      run (circuit gate s) (1950*n) (-(1170:Int)*n+4) := by
    rw [atSite,front];congr 1 <;> omega
  rw [a] at p
  dsimp only [row]
  rw [orbit,cycle,←p]
  unfold atSite front
  congr 2 <;> omega

theorem use_first (h : Running gate x s) : changeFirst x = altered x (toggle s) := by
  have q : Ready x s (.swap::.swap::(compile gate++[])) (field (block gate)) := h.ready
  have w := natural_swap (q.onward (!s.2)).2
  change onward (onward x (!s.2)) s.1 = _ at w
  rw [changeFirst,reads h.2,altered,both,
    show (toggle s).2=(!s.2) by rfl,show (toggle s).1=s.1 by rfl,w,
    ←stage_one,←stage_add]

theorem use_second (h : Running gate x s) : changeSecond x = altered x (switch s) := by
  rw [changeSecond,reads h.2,altered,both,
    show (switch s).2=s.2 by rfl,natural_swap h.2]
  rfl

theorem triple (s : Pair) : gate (gate (gate (gate s))) = gate s := by
  obtain ⟨c,b⟩ := s
  cases c <;> cases b <;> rfl

theorem no_fixed (s : Pair) : gate s ≠ s := by
  obtain ⟨c,b⟩ := s
  cases c <;> cases b <;> decide +kernel

theorem clock (s : Pair) (n : Nat) :
    observe (row s) (n+4) = observe (row s) (n+1) ∧
    observe (row s) (n+1) ≠ observe (row s) n := by
  simp [row,orbit,cycle,triple,no_fixed]

private theorem apart (u v : Pair) (ne : gate u ≠ gate v) (n : Nat) :
    cycle gate (gate u) n ≠ cycle gate (gate v) n := by
  induction n generalizing u v with
  | zero => exact ne
  | succ n ih =>
    have q : gate (gate u) ≠ gate (gate v) := by
      intro e
      exact ne (by rw [←triple u,←triple v,e])
    have e (a : Pair) (k : Nat) :
        cycle gate a (k+1) = cycle gate (gate a) k := by
      induction k with
      | zero => rfl
      | succ k hk => rw [cycle, hk,cycle]
    rw [e,e]
    exact ih _ _ q

theorem permanent (s : Pair) (n k : Nat) :
    let x := atLetter (row s) n
    let y := stage x 13
    let a := changeFirst x
    let b := changeSecond x
    observe a k ≠ observe y k ∧ observe b k ≠ observe y k ∧
    Same (atLetter a k) (atLetter y k) 0 ∧ Same (atLetter b k) (atLetter y k) 0 := by
  have h := (running gate s).each n
  let t := cycle gate s n
  have a := h.intervene (toggle t)
  have b := h.intervene (switch t)
  have w := h.step
  have ne (z : Pair) : gate (toggle z) ≠ gate z ∧ gate (switch z) ≠ gate z := by
    obtain ⟨c,b⟩ := z
    cases c <;> cases b <;> decide +kernel
  dsimp only [row]
  rw [use_first h,use_second h,a.readout,b.readout,w.readout]
  exact ⟨apart _ _ (ne t).1 k,apart _ _ (ne t).2 k,
    fun i hi => ((a.each k).1 i hi).trans ((w.each k).1 i hi).symm,
    fun i hi => ((b.each k).1 i hi).trans ((w.each k).1 i hi).symm⟩

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live.Feedback
