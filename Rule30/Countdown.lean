import Rule30.CountRail

/-!
A fixed clock outputs an actual trit at 32-beat intervals. It emits
a stream of ones, then a zero in response to the arriving register.
There is no reset between samples. One beat is twelve Rule 30 ticks.
-/
namespace Rule30.Countdown
open Packet Plan.Packed CountRail
open Weighted (Op Q cells chunk chunk_sound)

def header : Nat := 0x7e381ed
def beat (s : Nat) := evolve (join 1 27 s guard) 12 &&& ones 27

def phase : Nat → Nat
  | 0 => header
  | k+1 => beat (phase k)

theorem period : phase 32 = header := by decide +kernel

theorem add_period (m : Nat) : phase (32+m) = phase m := by
  induction m with
  | zero => exact period
  | succ m ih =>
    rw [← Nat.add_assoc,phase,ih,phase]

theorem cycle (n k : Nat) : phase (32*n+k) = phase k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (32*n),Nat.add_assoc,add_period,ih]

def edge (a : Int) (m : Nat) := a+↑(12*m)

structure Loaded (x : Row) (a : Int) (q : Q) (u : List Op) : Prop where
  clock : Has x a 27 header
  program : Supply x (a+27) q u

variable {x : Row} {a : Int} {q : Q} {u : List Op}

theorem Loaded.safe (h : Loaded x a q u) (k : Nat) (hk : k ≤ beats u q) :
    Has (run x (12*k)) (edge a k+27) 40 guard := by
  have z := h.program.complete.1 k hk
  rwa [show a+27+↑(12*k) = edge a k+27 by unfold edge; omega] at z

theorem Loaded.trace (h : Loaded x a q u) (k : Nat) (hk : k ≤ beats u q) :
    Has (run x (12*k)) (edge a k) 27 (phase k) := by
  induction k with
  | zero => simpa [edge,run,phase] using h.clock
  | succ k ih =>
    have v := (ih (by omega)).append (h.safe k (by omega))
    have y := v.after (m:=27) 12 (by decide)
    rw [phase,Nat.mul_succ,run_add]
    intro i hi
    rw [beat,Nat.testBit_and,show (ones 27).testBit i = true by simp [hi],Bool.and_true,y i hi]
    congr 1
    unfold edge
    omega

theorem slow :
    agree 16 (phase 3) (trit.state 1) = true := by decide +kernel

def fastData := join 1 67 (join 1 27 header guard) (trit.state 2)

theorem fast :
    16 ≤ (chunk 83 fastData 12).1 ∧
    agree 16 (chunk 83 fastData 12).2 (trit.state 0) = true := by decide +kernel

theorem Loaded.collision (h : Loaded x a q u) (hq : Square.finish u q = 2)
    (m : Nat) (hm : beats u q = 32*m) :
    Has (run x (12*(32*m))) (edge a (32*m)) 83 fastData := by
  have start := h.trace (32*m+0) (by omega)
  rw [cycle,phase,Nat.add_zero] at start
  have whole := start.append (h.safe (32*m) (by omega))
  have r := h.program.complete.2
  rw [hq,hm,show a+27+↑(12*(32*m))+40 = edge a (32*m)+↑(27+40:Nat) by unfold edge; omega] at r
  have both : Has (run x (12*(32*m))) (edge a (32*m)) 83 fastData := whole.append r
  exact both

theorem Loaded.final (h : Loaded x a q u) (hq : Square.finish u q = 2)
    (m : Nat) (hm : beats u q = 32*m) :
    Has (run x (12*(32*m+3))) (edge a (32*m+3)) 16 (trit.state 0) := by
  have both := h.collision hq m hm
  have z := (chunk_sound both 12 (by have := fast.1; omega)).replace fast.1 fast.2
  rwa [← run_add,show 12*(32*m)+3*12 = 12*(32*m+3) by omega,
    show edge a (32*m)+↑(3*12:Nat) = edge a (32*m+3) by unfold edge; omega] at z

def tick (i : Nat) := 384*i+36

theorem Loaded.poll (h : Loaded x a q u) (hq : Square.finish u q = 2)
    (m : Nat) (hm : beats u q = 32*m) (i : Nat) (hi : i ≤ m) :
    Has (run x (tick i)) (a+↑(tick i)) 16 (trit.state (if i < m then 1 else 0)) := by
  rw [show tick i = 12*(32*i+3) by unfold tick; omega]
  by_cases lt : i < m
  · have z := h.trace (32*i+3) (by omega)
    rw [cycle] at z
    rw [if_pos lt]
    exact z.replace (by decide) slow
  · rw [if_neg lt,show i = m by omega]
    exact h.final hq m hm

theorem Loaded.taps (h : Loaded x a q u) (hq : Square.finish u q = 2)
    (m : Nat) (hm : beats u q = 32*m) (i : Nat) (hi : i ≤ m) :
    run x (tick i) (a+↑(tick i)+8) = decide (i < m) := by
  refine (h.poll hq m hm i hi 8 (by decide)).symm.trans ?_
  by_cases lt : i < m
  · rw [if_pos lt,decide_eq_true lt]; decide
  · rw [if_neg lt,decide_eq_false lt]; decide

/-- The first 27 sites are still the scheduled phases at the two
intermediate beats on the way to the zero trit. -/
private theorem early (i : Fin 3) :
    27 ≤ (chunk 83 fastData (4*i.val)).1 ∧
    agree 27 (chunk 83 fastData (4*i.val)).2 (phase i.val) = true :=
  by decide +revert +kernel

theorem Loaded.extended (h : Loaded x a q u) (hq : Square.finish u q = 2)
    (m : Nat) (hm : beats u q = 32*m) (k : Nat) (hk : k < 32*m+3) :
    Has (run x (12*k)) (edge a k) 27 (phase k) := by
  by_cases le : k ≤ beats u q
  · exact h.trace k le
  let i : Fin 3 := ⟨k-32*m,by omega⟩
  have both := h.collision hq m hm

  have ok := early i
  have z := (chunk_sound both (4*i.val) (by omega)).replace ok.1 ok.2
  have e : k = 32*m+i.val := by unfold i; dsimp; omega
  rw [← run_add,show 12*(32*m)+3*(4*i.val) = 12*k by omega,
      show edge a (32*m)+↑(3*(4*i.val)) = edge a k by unfold edge; omega] at z
  rw [show phase k = phase i.val by rw [e,cycle]]
  exact z

def encoded (a : Int) (left : Row) (q : Q) (u : List Op) : Row :=
  seed (a+27) (fun i => if i < a then left i else header.testBit (i-a).toNat) q u

theorem init (a : Int) (left : Row) (q : Q) (u : List Op) :
    Loaded (encoded a left q u) a q u := by
  refine ⟨?_,prepared _ _ _ _⟩
  intro i hi
  rw [encoded,seed,if_pos (by omega),if_neg (by omega),
      show (a+↑i-a).toNat = i by omega]

theorem exterior (a : Int) (left : Row) (q : Q) (u : List Op) :
    (∀ i < a, encoded a left q u i = left i) ∧
    ∀ i ≥ a+83+↑(cells u), encoded a left q u i = false := by
  constructor
  · intro i hi
    rw [encoded,seed,if_pos (by omega),if_pos hi]
  · intro i hi
    exact blank (a+27) _ q u i (by omega)

end Rule30.Countdown
