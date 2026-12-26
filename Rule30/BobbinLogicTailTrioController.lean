import Rule30.BobbinLogicTailTrioSupply

/-! A single five-appendant binary seed works at all prefixes of a
bounded execution. The control state and arithmetic register are
regenerated. The selector stock still depends on the requested budget. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {h k : Nat} {p : Table h k} {n m x y : Nat}
variable {f g : Pair} {q r w : Word}

def seed (f : Pair) (q : Word) (x : Nat) (u : Tape) :=
  Trio.tape ((guard q).load (f.load u)) (5*x+3)

theorem binary (s : Chain p n f g) (t : Runs p n q x r y w)
    {u v : Tape} (j : Sends (trace w) u (trace w) v) :
    let a := seed f q x u
    read a (stamp a (100*period h k*n))=state r (g.load v) y := by
  dsimp only
  rw [Fifo.exact,seed]
  have e (v : Tape) (z : Nat) : scan 0 (Trio.tape v z)=board v z := Energy.install _ _
  rw [e]
  exact s.execute t j

/-- A common literal residual at any date, before any observation
of the initial state, operand, auxiliary bits or branch sequence. -/
theorem everyPrefix (p : Table h k) (N n : Nat) (l : n≤N) :
    ∃g, Chain p (N-n) g empty ∧
      ∀ ⦃q x r y w⦄, Runs p n q x r y w → ∀v : Word,
        let a := seed (supply p N) q x (v.map code)
        read a (stamp a (100*period h k*n))=state r (g.load (v.map code)) y := by
  have c := sufficient p N
  have b : Chain p (n+(N-n)) (supply p N) empty := by rw [Nat.add_sub_of_le l];exact c
  obtain ⟨g,s,z⟩ := b.cut
  exact ⟨g,z,fun _ _ _ _ w t v => binary s t (preserve w v)⟩

theorem finish (t : Runs p n q x r y w) (v : Tape) :
    let a := seed (supply p n) q x (later (period h k*n) v)
    read a (stamp a (100*period h k*n))=state r v y := by
  have g := binary (sufficient p n) t (deliver _ v w t.length)
  rw [show empty.load v=v by simp only [Pair.load,empty,List.nil_append,List.append_nil]] at g
  exact g

def overhead (h k : Nat) := 8^((period h k).log2+1)*allowance
def constant (p : Table h k) := (selector p).width + 4*overhead h k

theorem sizeLevel (p : Table h k) (j n : Nat) (l : n≤2^j) :
    (supply p n).width ≤ 8^j*constant p := by
  induction j generalizing n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,constant]
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · rw [supply];exact Nat.zero_le _
    · rw [supply];exact Nat.le_add_right _ _
  | succ j ih =>
    rw [Nat.pow_succ] at l
    match n with
    | 0 => rw [supply];exact Nat.zero_le _
    | 1 =>
      rw [supply]
      exact Nat.le_trans (Nat.le_add_right _ (4*overhead h k))
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    | m+2 =>
      let n := (m+2)/2
      let d := (period h k).log2+1
      have u : 0<period h k := by unfold period;omega
      have a := ih n (by omega)
      have b := ih (m+2-n) (by omega)
      have t : period h k*n ≤ 2^(j+d) := by
        rw [Nat.pow_add,Nat.mul_comm (period h k)]
        have y : period h k<2^d := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
        exact Nat.mul_le_mul (by omega) (Nat.le_of_lt y)
      have e := mergeSize (supply p n) (supply p (m+2-n)) _ _ t
      rw [Nat.pow_add,Nat.mul_assoc (8^j)] at e
      rw [supply]
      refine Nat.le_trans e ?_
      have r : 8^j*(4*overhead h k) ≤ 8^j*constant p :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      rw [Nat.mul_left_comm (8^j) 4] at r
      rw [Nat.pow_succ 8 j,Nat.mul_comm (8^j) 8,Nat.mul_assoc 8 (8^j) (constant p)]
      change _ + _ + 8*(8^j*overhead h k) ≤ _
      omega

theorem cubic (p : Table h k) (n : Nat) (q : Word) (x : Nat) (v : Tape) :
    (seed (supply p n) q x v).length ≤
      35*(5*x+3) + 5*(guard q).width + 5*v.length + 40*(n+1)^3*constant p := by
  let j := (n+1).log2
  have a : n+1<2^(j+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have b : 2^j≤n+1 := Nat.log2_self_le (by omega)
  have g := sizeLevel p (j+1) n (by omega)
  have e : 8^(j+1) ≤ 8*(n+1)^3 := by
    rw [Nat.pow_succ,Nat.mul_comm _ 8,show 8^j=(2^j)^3 by
      rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
  have f := Nat.mul_le_mul_right (constant p) e
  rw [Nat.mul_assoc 8] at f
  rw [seed,literalSize,loadSize,loadSize,Nat.mul_assoc 40]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
