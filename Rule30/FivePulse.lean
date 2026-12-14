import Rule30.Pulse
import Rule30.Packet

/-!
Five-state pulses. A single raw bit at a control site switches between
two permutations. A third, fixed permutation suffices to generate S₅.
Each receiving block restores every earlier program cell and sends a
new pulse to the next block on the left.
-/
namespace Rule30.Pulse.Five
open Rule30.Packet Rule30.Plan.Packed

abbrev State := Fin 5
abbrev Op := Option Bool

def word (s : State) : Nat := [12,16,19,24,27][s.val]!
def act (q : Op) (s : State) : State :=
  match q with
  | none => [4,1,3,2,0][s.val]!
  | some false => [3,0,4,1,2][s.val]!
  | some true => [1,0,4,3,2][s.val]!

/-- Low bit first. Only bit 8 changes between the two live commands. -/
def bits : Op → Nat
  | none => 39168
  | some false => 194048
  | some true => 194304

private def pre : Op → Nat
  | none => 33647
  | some false => 184585
  | some true => 184392

theorem switch (b : Bool) (i : Nat) :
    (bits (some b)).testBit i = if i = 8 then b else (bits (some false)).testBit i := by
  by_cases small : i < 18
  · have test : ∀ b : Bool, ∀ j : Fin 18, (bits (some b)).testBit j.val =
        if j.val = 8 then b else (bits (some false)).testBit j.val := by decide +kernel
    exact test b ⟨i,small⟩
  have value (u : Bool) : (bits (some u)).testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show bits (some u) < 2^18 by cases u <;> decide)
      (Nat.pow_le_pow_right (by decide) (show 18 ≤ i by omega)))
  rw [if_neg (by omega),value,value]

private theorem valid (q : Op) : evolve (pre q) 10 = bits q ∧ pre q < 2^18 ∧ bits q < 2^18 := by
  cases q with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

private theorem exact_word (s : State) :
    agree 5 (evolve (join 1 8 0 (word s)) 4) (word s) = true ∧
    agree 5 (evolve (join 1 4 0 (word s)) 2) (word s) = true := by
  decide +revert +kernel

/-- A five-cell segment becomes the canonical word after four ticks
of free leftward travel. Sites beyond the segment are unrestricted. -/
def Enc (x : Row) (j : Int) (s : State) : Prop :=
  ∃ u : Nat, Has x j 5 u ∧ agree 5 (evolve (join 1 8 0 u) 4) (word s) = true

theorem canonical {x : Row} {j : Int} {s : State} (h : Has x j 5 (word s)) : Enc x j s :=
  ⟨_,h,(exact_word s).1⟩

private def fire (q : Op) (s : State) (r : Fin 32) :=
  evolve (join 1 20 (pre q) (join 1 5 (word s) r.val)) 10

private theorem gate :
    ∀ q : Op, ∀ s : State, ∀ r : Fin 32,
      agree 10 (fire q s r) (join 1 5 0 (fire q s r >>> 5)) = true ∧
      agree 5 (evolve (join 1 8 0 (fire q s r >>> 5)) 4) (word (act q s)) = true := by
  intro q; cases q with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

theorem step_row (x : Row) (t u : Nat) :
    cell x (t+u) = cell (cell x t) u := by
  induction u with
  | zero => funext j; simp
  | succ u ih =>
    funext j
    rw [← Nat.add_assoc, tick,tick,ih]

theorem start_row (x : Row) : cell x 0 = x := by funext i; simp

theorem future {x y : Row} {t : Nat} {i : Int}
    (e : ∀ j, i ≤ j → j ≤ i + 2*(t:Int) → x j = y j) :
    cell x t i = cell y t i := light_cone (fun j lo hi => e j (by omega) (by omega))

private theorem carried {x : Row} {j : Int} {n m a : Nat} (h : Has x j n a)
    (t : Nat) (fits : m+2*t ≤ n) :
    Has (cell x t) j m (evolve a t) := by
  intro i hi
  rw [h.after (m:=m) t fits _ hi,cell]
  congr 1
  omega

theorem hit {x : Row} (q : Op) {s : State} (cmd : Has x 0 20 (pre q))
    (inbox : Has x 20 5 (word s)) :
    Has (cell x 10) 0 5 0 ∧ Enc (cell x 10) 5 (act q s) := by
  let more (i : Nat) := x (25+i)
  let r : Fin 32 := ⟨pack more 5,pack_lt more 5⟩
  have tail : Has x (20+↑(5:Nat)) 5 r.val := by
    intro i hi
    simp [r,more,pack_bit,hi]
  have full := cmd.append (b:=join 1 5 (word s) r.val) (m:=5+5) (inbox.append tail)
  have base := carried (m:=10) full 10 (by decide)
  have h := (base.replace (m:=10) (b:=join 1 5 0 (fire q s r >>> 5))
    (by decide) (gate q s r).1)
  obtain ⟨a,b⟩ := Has.split (n:=5) (m:=5) h
  exact ⟨a,_,b,(gate q s r).2⟩

private theorem blank {x : Row} {j : Int} {n : Nat}
    (h : ∀ i, j ≤ i → i < j+n → x i = false) : Has x j n 0 := by
  intro i hi
  rw [h _ (by omega) (by omega)]
  simp

theorem travel {x : Row} {s : State} (k : Nat) (j : Int) (inbox : Enc x j s)
    (gap : ∀ i, j-2*(↑(4+2*k:Nat):Int) ≤ i → i < j → x i = false) :
    Has (cell x (4+2*k)) (j-2*(↑(4+2*k:Nat):Int)) 5 (word s) := by
  induction k with
  | zero =>
    obtain ⟨u,state,norm⟩ := inbox
    have b : Has x (j-8) 8 0 := blank (fun i lo hi => gap i (by omega) (by omega))
    have all := b.append (m:=5) (b:=u) (by rw [show j-8+↑(8:Nat) = j by omega]; exact state)
    exact (carried (m:=5) all 4 (by decide)).replace (Nat.le_refl _) norm
  | succ k ih =>
    let t := 4+2*k
    have index : 4+2*(k+1) = t+2 := by unfold t;omega
    rw [index] at gap ⊢
    have state := ih (fun i lo hi => gap i (by unfold t; omega) hi)
    let l := j-2*(↑(t+2:Nat):Int)
    have b : Has (cell x t) l 4 0 := by
      apply blank
      intro i lo hi
      rw [future (y:=fun _ => false) (fun u h1 h2 => gap u (by omega) (by unfold l at hi;omega))]
      exact front (L:=i-1) (fun _ _ => rfl) t i (by omega)
    have all := b.append (m:=5) (b:=word s) (by
      rw [show l+↑(4:Nat) = j-2*(↑(4+2*k:Nat):Int) by unfold l t;omega]
      exact state)
    rw [step_row]
    exact (carried (m:=5) all 2 (by decide)).replace (Nat.le_refl _) (exact_word s).2


/-- How much left storage needs restoring. The times are common to all
commands, input bits and pulse states. -/
def duration (m : Nat) := delay 17 m
def distance (m : Nat) := 2*duration m-5

theorem even (m : Nat) : ∃ k, duration m = 4+2*k+10 := by
  unfold duration delay
  rw [show 17+m = 16+m+1 by omega, Nat.pow_succ]
  exact ⟨2^(16+m)-7,by have : 16+m < 2^(16+m) := Nat.lt_two_pow_self; omega⟩

theorem gap (m : Nat) : 22 ≤ distance m ∧ distance m+5 = 2*duration m := by
  obtain ⟨k,hk⟩ := even m
  rw [distance,hk]
  omega

def block (left : Row) (q : Op) : Row :=
  fun j => if j < 0 then left j else (bits q).testBit j.toNat

theorem empty {left : Row} {q : Op} : Blank (block left q) 17 := by
  intro i hi
  rw [block,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (valid q).2.2
    (Nat.pow_le_pow_right (by decide) (show 18 ≤ i.toNat by omega)))

private theorem setup {x : Row} {m t : Nat} (q : Op) (left : Row)
    (e : duration m = t+10)
    (h : ∀ i : Int, -(m:Int) ≤ i → i < 2*(duration m:Int) → x i = block left q i) :
    Has (cell x t) 0 20 (pre q) := by
  let p (i : Int) := if i < 0 then false else (pre q).testBit i.toNat
  have raw : Has p 0 38 (pre q) := by
    intro i hi
    simp [p]
  have prior : Blank p 17 := by
    intro i hi
    rw [show p i = (pre q).testBit i.toNat by simp [p,show ¬ i < 0 by omega]]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (valid q).2.1
      (Nat.pow_le_pow_right (by decide) (show 18 ≤ i.toNat by omega)))
  have same (j : Int) (hj : 0 ≤ j) : block left q j = cell p 10 j := by
    by_cases big : 17 < j
    · rw [empty _ big,front prior _ _ big]
    have a := carried (m:=18) raw 10 (by decide) (j.toNat) (by omega)
    rw [(valid q).1,Int.zero_add,Int.toNat_of_nonneg hj] at a
    rwa [block,if_neg (by omega)]
  intro i hi
  have old := periodic prior 0 m (0+i) (by omega)
  simp only [Nat.zero_add,show delay 17 m = 10+t by change duration m = _;omega,
    step_row,start_row] at old
  have hp : (pre q).testBit i = p (0+i) := by simp [p]
  rw [hp,← old]
  apply future
  intro j jl jr
  rw [h j (by omega) (by omega),same j (by omega)]

/-- The previous program prefix is exactly restored, followed by five
zeros and the new pulse. -/
structure Done (x left : Row) (m : Nat) (s : State) : Prop where
  old : ∀ j : Int, -(m:Int) ≤ j → j < 0 → x j = left j
  zero : ∀ j : Int, 0 ≤ j → j < 5 → x j = false
  data : Enc x 5 s

theorem receive {x : Row} {m : Nat} {s : State} (q : Op) (left : Row)
    (h : ∀ i : Int, -(m:Int) ≤ i → i < 2*(duration m:Int) → x i = block left q i)
    (sig : Enc x (2*(duration m:Int)) s) :
    Done (cell x (duration m)) left m (act q s) := by
  obtain ⟨k,hk⟩ := even m
  have recv := setup q left hk h
  have send := travel k _ sig (fun i lo hi => by
    rw [h i (by omega) hi,empty _ (by omega)])
  rw [show 2*(duration m:Int)-2*(↑(4+2*k:Nat):Int) = 20 by omega] at send
  have both := hit q recv send
  rw [← step_row, ← hk] at both
  refine ⟨?_,?_,both.2⟩
  · intro i lo hi
    have h' : cell x (duration m) i = cell (block left q) (duration m) i :=
      future (fun j jl jr => h j (by omega) (by omega))
    have old := periodic (empty (left:=left) (q:=q)) 0 m i lo
    rw [Nat.zero_add,start_row] at old
    rw [h',duration,old,block,if_pos hi]
  · intro j lo hi
    have e := both.1 (j.toNat) (by omega)
    rw [Int.zero_add,Int.toNat_of_nonneg lo] at e
    simpa using e.symm

end Rule30.Pulse.Five
