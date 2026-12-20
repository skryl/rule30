import Rule30.BobbinLogicReturnUniform
import Rule30.BobbinLogicEnergyResult

/-!
Autonomous operation. The cursor history *actually produced* by the
five-rule source distinguishes the multiplicity modulo the maximum
possible power of five. Both flanks can be arbitrary, provided the same
two flanks occur on the two inputs compared. Sweeps count traversals of
the current queue, which can differ in length between inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act rep history)
open Branch (rank)
set_option Elab.async false

variable {n : Nat} {w : Tape}

theorem reduce (w s : Tape) (size : s.length = n) (a : Nat) :
    act (rep w a) s = act (rep w (a % 5^rank n)) s := by
  have h := Branch.cancel w s
  rw [size] at h
  have t := Nat.mod_add_div a (5^rank n)
  rw [Nat.add_comm] at t
  calc
    act (rep w a) s = act (rep w (5^rank n * (a / 5^rank n) + a % 5^rank n)) s :=
      congrArg (fun x => act (rep w x) s) t.symm
    _ = _ := by rw [rep.add, Action.append, Branch.powerReturn h]

theorem residue (s : Tape) (size : s.length = n) (h : Full n w)
    (a b : Nat) : act (rep w a) s = act (rep w b) s ↔ a % 5^rank n = b % 5^rank n := by
  rw [reduce w s size a,reduce w s size b]
  have strict (i j : Nat) (l : i<j) (r : j < 5^rank n) :
      act (rep w i) s ≠ act (rep w j) s := by
    intro e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
    rw [rep.add,Action.append] at e
    have d := (h _ ((Action.length ..).trans size) k).mp e.symm
    have := Nat.le_of_dvd (by omega) d
    omega
  have small (a : Nat) := Nat.mod_lt a (Nat.pow_pos (a := 5) (n := rank n) (by decide))
  constructor
  · intro e
    exact Nat.le_antisymm
      (Nat.le_of_not_lt fun g => strict _ _ g (small a) e.symm)
      (Nat.le_of_not_lt fun g => strict _ _ g (small b) e)
  · intro e;rw [e]

def setup (p : Digit) (l w r : Tape) (a : Nat) : State := ⟨p,l++rep w a++r⟩

theorem context (s : Tape) (size : s.length = n) (h : Full n w)
    (l r : Tape) (a b : Nat) :
    act (l++rep w a++r) s = act (l++rep w b++r) s ↔ a % 5^rank n = b % 5^rank n := by
  have eq := residue (act l s) ((Action.length ..).trans size) h a b
  have back (t : Tape) (size : t.length=n) : act (Action.inv n r) (act r t) = t := by
    rw [← Action.append, (Action.inverse r t n size).1]
  simp only [Action.append]
  refine ⟨fun e => eq.mp ?_,fun e => congrArg (act r) (eq.mpr e)⟩
  have t := congrArg (act (Action.inv n r)) e
  have z (k : Nat) : (act (rep w k) (act l s)).length = n := by
    rw [Action.length, Action.length,size]
  rwa [back _ (z a),back _ (z b)] at t

theorem lag (s : State) (j : Nat) : act s.ones (history s j) = history (turn s) j := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [history,act,history]
    exact congrArg (List.cons _) (ih (turn s))

def agree (x y : State) (h : Nat) :=
  ∀ i, i ≤ h → (turns x i).write = (turns y i).write

theorem agree.tail {x y : State} (e : agree x y (n+1)) :
    agree (turn x) (turn y) n := by
  intro i l
  have z := e (1+i) (by omega)
  rw [turns.add,turns.add] at z
  exact z

theorem agree.trace {x y : State} (e : agree x y n) :
    history x (n+1) = history y (n+1) := by
  induction n generalizing x y with
  | zero => exact congrArg (fun p => [p]) (show x.write=y.write from e 0 (by omega))
  | succ n ih =>
    have r : x.write = y.write := e 0 (by omega)
    change x.write::history (turn x) (n+1)=y.write::history (turn y) (n+1)
    rw [r,ih e.tail]

theorem agree.action {x y : State} (e : agree x y n) :
    act x.ones (history x n) = act y.ones (history x n) := by
  cases n with
  | zero => rfl
  | succ n =>
    have t : agree x y n := fun i l => e i (by omega)
    rw [lag,t.trace,lag]
    exact e.tail.trace

theorem Full.compare (h : Full n w) (p : Digit) (l r : Tape) (a b : Nat) :
    agree (setup p l w r a) (setup p l w r b) n ↔ a % 5^rank n = b % 5^rank n := by
  constructor
  · intro e
    exact (context _ (Block.history_size _ n) h l r a b).mp e.action
  intro e j small
  have d := Nat.pow_dvd_pow 5 (show rank j ≤ rank n by unfold rank;omega)
  have g : a % 5^rank j = b % 5^rank j := by
    rw [← Nat.mod_mod_of_dvd a d,← Nat.mod_mod_of_dvd b d,e]
  suffices eq : Branch.Same j (l++rep w a++r) (l++rep w b++r) by
    have t := congrArg State.write (Block.follows p _ _ j eq)
    exact t
  intro s size
  simp only [Action.append]
  rw [reduce w _ ((Action.length ..).trans size) a,
    reduce w _ ((Action.length ..).trans size) b,g]

def probe (p : Digit) (l w r : Tape) (a j : Nat) : Digit :=
  let x := Energy.literal p (l++rep w a++r)
  (read x (stamp x j)).write

theorem raw (p : Digit) (l w r : Tape) (a j : Nat) :
    probe p l w r a j = (turns (setup p l w r a) j).write := by
  dsimp only [probe]
  rw [Fifo.exact,Energy.install]
  rfl

theorem detect (h : Nat) : ∃ w, ∀ p l r a b n, n ≤ h →
    ((∀ j, j ≤ n → probe p l w r a j = probe p l w r b j) ↔
      a % 5^rank n = b % 5^rank n) := by
  obtain ⟨w,f⟩ := uniform h
  refine ⟨w,fun p l r a b n l' => ?_⟩
  simp only [raw]
  exact (f n l').compare p l r a b

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
