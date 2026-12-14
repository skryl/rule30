import Rule30.Weighted

/-!
An interface for changing the width and interpretation of a register
in the middle of a program. A packet carries its own wire certificate.
Programs can start with just a 24-cell guard on the left. No exterior
cells are constrained.
-/
namespace Rule30.Channel
open Packet Plan.Packed Weighted

structure Word where
  len : Nat
  data : Nat

/-- Last 24 sites of AA, AB, BB or BA, in that order. -/
def joint : Fin 4 → Nat
  | 0 => 0x1c4071
  | 1 => 0xfc7101
  | 2 => 0xfc710f
  | 3 => 0x1c43f1

structure Token extends Word where
  phase : Fin 4 → Fin 4
  safe : ∀ r, let strip := join 1 24 (joint r) data
              agree len (evolve strip 12) strip = true ∧
              agree 24 (strip >>> len) (joint (phase r)) = true

def Tape (x : Row) (j : Int) : List Token → Prop
  | [] => ∃ r, Has x (j-24) 24 (joint r)
  | c::u => Has x (j-c.len) c.len c.data ∧ Tape x (j-c.len) u

def span : List Token → Nat
  | [] => 0
  | c::u => c.len + span u

theorem span_append (u v : List Token) : span (u++v) = span u + span v := by
  induction u <;> simp_all [span, Nat.add_assoc]

variable {x y : Row} {j : Int} {u v : List Token} {c : Token} {src dst : Word}

theorem Tape.safe (h : Tape x j u) :
    (∃ r, Has x (j-24) 24 (joint r)) ∧
    ∀ i, j-↑(span u)-24 ≤ i → i < j-24 → run x 12 (i+12) = x i := by
  induction u generalizing j with
  | nil => exact ⟨h,fun i lo hi => by simp only [span] at lo; omega⟩
  | cons c u ih =>
    rw [Tape] at h
    obtain ⟨⟨r,last⟩,prev⟩ := ih h.2
    have word := h.1
    rw [show j-↑c.len = j-↑c.len-24+↑(24:Nat) by omega] at word
    have strip := last.append word
    rw [Nat.add_comm] at strip
    obtain ⟨tail,next⟩ := valid_tail strip (c.safe r)
    rw [show j-↑c.len-24+↑c.len = j-24 by omega] at tail next
    refine ⟨⟨_,tail⟩,?_⟩
    rw [span, Int.natCast_add]
    intro i lo hi
    by_cases early : i < j-↑c.len-24
    · exact prev _ (by omega) early
    exact next _ (by omega) hi

theorem Tape.shift (h : Tape x j u) (same : ∀ i, j-↑(span u)-24 ≤ i → i < j →
    y (i+12) = x i) : Tape y (j+12) u := by
  induction u generalizing j with
  | nil =>
    obtain ⟨r,last⟩ := h
    rw [span] at same
    refine ⟨r,?_⟩
    intro i hi
    rw [last i hi,show j+12-24+↑i = j-24+↑i+12 by omega,same _ (by omega) (by omega)]
  | cons c u ih =>
    rw [Tape] at h ⊢
    rw [span, Int.natCast_add] at same
    constructor
    · intro i hi
      rw [h.1 i hi,show j+12-↑c.len+↑i = j-↑c.len+↑i+12 by omega,
        same _ (by omega) (by omega)]
    · rw [show j+12-↑c.len = j-↑c.len+12 by omega]
      exact ih h.2 (fun i lo hi => same i (by omega) (by omega))

private theorem Tape.verify_all {size s target n v t : Nat} (h : Tape x j u)
    (last : Has x (j-24) 24 s) (input : Has x (j-24) n v)
    (ok : verifyWidth size s target n v t = true) :
    (∀ k ≤ t, Tape (run x (12*k)) (j+↑(12*k)) u ∧
      ∀ i, j-↑(span u)-24 ≤ i → i < j → run x (12*k) (i+↑(12*k)) = x i) ∧
    Has (run x (12*t)) (j+↑(12*t)) size target := by
  induction t generalizing x j n v with
  | zero =>
    simp only [verifyWidth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have reg := (Has.split (n:=24) (m:=size) (input.replace ok.1 ok.2)).2
    constructor
    · intro k hk
      have := Nat.eq_zero_of_le_zero hk
      simpa [this,run]
    · simpa [run] using reg
  | succ t ih =>
    simp only [verifyWidth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have mid := chunk_sound input 4 (by have := ok.1.1; omega)
    rw [show 3*4 = 12 by decide, show j-24+↑(12:Nat) = j+12-24 by omega] at mid
    have same := mid.replace ok.1.1 ok.1.2
    have moved : ∀ i, j-↑(span u)-24 ≤ i → i < j → run x 12 (i+12) = x i := by
      intro i lo hi
      by_cases far : i < j-24
      · exact h.safe.2 i lo far
      have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rwa [show j+12-24+↑(i-(j-24)).toNat = i+12 by omega,
        show j-24+↑(i-(j-24)).toNat = i by omega] at eq
    obtain ⟨rail,reg⟩ := ih (h.shift moved) same mid ok.2
    constructor
    · intro k hk
      cases k with
      | zero => simpa [run]
      | succ k =>
        rw [show 12*(k+1) = 12+12*k by omega, run_add, Int.natCast_add, ← Int.add_assoc]
        obtain ⟨tape,kept⟩ := rail k (by omega)
        refine ⟨tape,?_⟩
        intro i lo hi
        rw [← Int.add_assoc,kept _ (by omega) (by omega)]
        exact moved i lo hi
    · rw [show 12*(t+1) = 12+12*t by omega, run_add, Int.natCast_add, ← Int.add_assoc]
      exact reg

/-- A successful transition consumes one packet, replaces the encoded
register with a possibly different word, and preserves every future packet. -/
structure Ready (x : Row) (j : Int) (src : Word) (u : List Token) : Prop where
  tape : Tape x j u
  reg : Has x j src.len src.data

def Fits (c : Token) (src dst : Word) (units : Nat) :=
  ∀ r, verifyWidth dst.len (joint r) dst.data (24+(c.len+src.len))
    (join 1 24 (joint r) (join 1 c.len c.data src.data)) units = true

instance (c : Token) (src dst : Word) (units : Nat) :
    Decidable (Fits c src dst units) := by unfold Fits; infer_instance

variable {k : Nat}

theorem Ready.watch (h : Ready x j src (c::u)) (ok : Fits c src dst k) :
    Ready (run x (12*k)) (j+↑(12*k)-c.len) dst u ∧
    ∀ l ≤ k, ∀ i, j-↑c.len-↑(span u)-24 ≤ i → i < j-↑c.len →
       run x (12*l) (i+↑(12*l)) = x i := by
  obtain ⟨⟨word,tape⟩,reg⟩ := h
  obtain ⟨⟨r,tail⟩,_⟩ := tape.safe
  have input := word.append (m:=src.len) (b:=src.data) (by rw [Int.sub_add_cancel]; exact reg)
  have all := tail.append (m:=c.len+src.len) (b:=join 1 c.len c.data src.data)
    (by rw [show j-↑c.len-24+↑(24:Nat) = j-↑c.len by omega]; exact input)
  obtain ⟨kept,out⟩ := tape.verify_all tail all (ok r)
  rw [show j+↑(12*k)-↑c.len = j-↑c.len+↑(12*k) by omega]
  exact ⟨⟨(kept _ (Nat.le_refl _)).1,out⟩,fun l hl => (kept l hl).2⟩

theorem Ready.next (h : Ready x j src (c::u)) (ok : Fits c src dst k) :
    Ready (run x (12*k)) (j+↑(12*k)-c.len) dst u := (h.watch ok).1

/-- A composable statement about a program fragment with no assumption
on the right tail and arbitrary unread packets to the left. -/
structure Pass (u : List Token) (src dst : Word) (ticks : Nat) : Prop where
  run : ∀ {x j v}, Ready x j src (u++v) →
    Ready (run x ticks) (j+↑ticks-↑(span u)) dst v

theorem Fits.pass (h : Fits c src dst k) : Pass [c] src dst (12*k) := by
  constructor
  intro x j v r
  simpa [span] using Ready.next (u:=v) (c:=c) r h

theorem Pass.nil : Pass [] src src 0 := by
  constructor
  intro x j v r
  simpa [run,span]

theorem Pass.comp {mid : Word} {m n : Nat} (a : Pass u src mid m) (b : Pass v mid dst n) :
    Pass (u++v) src dst (m+n) := by
  constructor
  intro x j w h
  rw [List.append_assoc] at h
  rw [run_add, span_append, show j+↑(m+n)-↑(span u+span v) =
    j+↑m-↑(span u)+↑n-↑(span v) by omega]
  exact b.run (a.run h)

theorem Pass.repeat {m : Nat} (p : Pass u src src m) (count : Nat) :
    Pass ((List.replicate count u).flatten) src src (m*count) := by
  induction count with
  | zero => exact Pass.nil
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.mul_succ, Nat.add_comm]
    exact p.comp ih

/-- The 20-cell B tile is also the left padding of a finite program. -/
def spacer : Token where
  len := 20
  data := 0xfc710
  phase := fun r => if r = 0 ∨ r = 3 then 1 else 2
  safe := by decide +kernel

def back : List Token → Nat → Bool
  | [], n => spacer.data.testBit (19-n%20)
  | c::cs, n =>
    if n < c.len then c.data.testBit (c.len-1-n) else back cs (n-c.len)

def initial (j : Int) (src : Word) (u : List Token) : Row := fun i =>
  if i < j then back u (j-1-i).toNat
  else (src.data &&& ones src.len).testBit (i-j).toNat

theorem tape_of_back (h : ∀ n : Nat, x (j-1-n) = back u n) : Tape x j u := by
  induction u generalizing j with
  | nil =>
    have ok : ∀ i : Fin 24, (joint 2).testBit i.val = back [] (23-i.val) := by
      decide +kernel
    refine ⟨2,?_⟩
    intro i hi
    rw [show (joint 2).testBit i = back [] (23-i) from ok ⟨i,hi⟩,← h]
    congr 1
    omega
  | cons c u ih =>
    constructor
    · intro i hi
      have z := h (c.len-1-i)
      rw [back, if_pos (show c.len-1-i < c.len by omega),
        show c.len-1-(c.len-1-i) = i by omega,
        show j-1-↑(c.len-1-i) = j-↑c.len+↑i by omega] at z
      exact z.symm
    · apply ih
      intro k
      have z := h (k+c.len)
      rwa [back,if_neg (show ¬k+c.len < c.len by omega),
        Nat.add_sub_cancel, show j-1-↑(k+c.len) = j-↑c.len-1-↑k by omega] at z

theorem back_append (u v : List Token) (i : Nat) :
    back (u++v) (span u+i) = back v i := by
  induction u with
  | nil => simp [span]
  | cons c u ih =>
    rw [List.cons_append,span,back,if_neg (by omega),
      show c.len+span u+i-c.len = span u+i by omega,ih]

theorem back_spacers (u : List Token) (k n : Nat) :
    back (u++List.replicate k spacer) n = back u n := by
  induction u generalizing n with
  | nil =>
    rw [List.nil_append]
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,back,back,show spacer.len = 20 by rfl]
      split
      · rw [Nat.mod_eq_of_lt (by omega : n < 20)]
      · rw [ih,back,show (n-20)%20=n%20 by omega]
  | cons c u ih =>
    rw [List.cons_append,back,back,ih]

theorem initialized (j : Int) (src : Word) (u : List Token) (k : Nat := 0) :
    Ready (initial j src u) j src (u++List.replicate k spacer) := by
  constructor
  · apply tape_of_back
    intro n
    rw [initial, if_pos (by omega), show (j-1-(j-1-↑n)).toNat = n by omega,back_spacers]
  · intro i hi
    simp [initial,show ¬(j+↑i < j) by omega,show j+↑i-j = ↑i by omega, Nat.testBit_and,hi]

theorem tails (j : Int) (src : Word) (u : List Token) :
    (∀ i < j-↑(span u), initial j src u i =
      spacer.data.testBit (19-(j-↑(span u)-1-i).toNat%20)) ∧
    ∀ i ≥ j+src.len, initial j src u i = false := by
  constructor
  · intro i hi
    rw [initial, if_pos (by omega),show (j-1-i).toNat =
      span u+(j-↑(span u)-1-i).toNat by omega]
    simpa [back] using back_append u [] (j-↑(span u)-1-i).toNat
  · intro i hi
    simp [initial,show ¬i < j by omega,Nat.testBit_and,show ¬(i-j).toNat < src.len by omega]

end Rule30.Channel
