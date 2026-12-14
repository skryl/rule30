import Rule30.Channel

/-!
A finite verified transition can consume a fixed, periodic stream forever.
The period extends only to the left. To the right we need only the initial
register. Each invocation preserves every finite prefix of the next stream.
-/
namespace Rule30.Channel
open Packet Weighted

variable {x : Row} {j : Int} {u v : List Token} {src dst : Word}

theorem Tape.prepend (h : Tape x (j-↑(span u)) v)
    (data : ∀ i : Nat, i < span u → x (j-1-↑i) = back u i) :
    Tape x j (u++v) := by
  induction u generalizing j with
  | nil => simpa [span] using h
  | cons c u ih =>
    rw [List.cons_append,Tape]
    rw [span,Int.natCast_add,← Int.sub_sub] at h
    simp only [span] at data
    constructor
    · intro i hi
      have val := data (c.len-1-i) (by omega)
      rw [back,if_pos (by omega : c.len-1-i < c.len),
        show c.len-1-(c.len-1-i) = i by omega,show j-1-↑(c.len-1-i) =
          j-↑c.len+↑i by omega] at val
      exact val.symm
    · apply ih h
      intro i hi
      have val := data (i+c.len) (by omega)
      rwa [back,if_neg (by omega : ¬ i+c.len < c.len),Nat.add_sub_cancel,
        show j-1-↑(i+c.len) = j-↑c.len-1-↑i by omega] at val

def cyclic (j : Int) (src : Word) (u : List Token) : Row := fun i =>
  if i < j then back u ((j-1-i).toNat % span u)
  else (src.data &&& Plan.Packed.ones src.len).testBit (i-j).toNat

theorem cyclic_tails (j : Int) (src : Word) (u : List Token) :
    (∀ i < j, cyclic j src u (i-↑(span u)) = cyclic j src u i) ∧
    ∀ i ≥ j+src.len, cyclic j src u i = false := by
  constructor
  · intro i hi
    rw [cyclic,if_pos (by omega),cyclic,if_pos hi,
      show (j-1-(i-↑(span u))).toNat = (j-1-i).toNat + span u by omega,Nat.add_mod_right]
  · intro i hi
    simp [cyclic,show ¬i < j by omega,Nat.testBit_and,show ¬(i-j).toNat < src.len by omega]

def copies (k : Nat) (u : List Token) := (List.replicate k u).flatten

theorem copies_succ (k : Nat) (u : List Token) :
    copies (k+1) u = u ++ copies k u := by
  simp only [copies,List.replicate_succ,List.flatten_cons]

theorem span_copies (k : Nat) (u : List Token) :
    span (copies k u) = span u*k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [copies_succ,span_append,ih,Nat.mul_succ,Nat.add_comm]

def Endless (x : Row) (j : Int) (src : Word) (u : List Token) :=
  ∀ k, Ready x j src (copies k u)

theorem tape_periodic (size : 24 ≤ span u)
    (data : ∀ i : Nat, x (j-1-i) = back u (i%span u)) (k : Nat) :
    Tape x j (copies k u) := by
  induction k generalizing j with
  | zero =>
    have sample := initialized j ⟨0,0⟩ u 0
    obtain ⟨r,guard⟩ := sample.tape.safe.1
    refine ⟨r,?_⟩
    intro i hi
    rw [guard i hi,initial,if_pos (by omega),show j-24+↑i = j-1-↑(23-i) by omega,
      data,Nat.mod_eq_of_lt (by omega : 23-i < span u)]
    congr 1
    omega
  | succ n ih =>
    rw [copies_succ]
    apply Tape.prepend
    · apply ih
      intro i
      rw [show j-↑(span u)-1-↑i = j-1-↑(i+span u) by omega,data,Nat.add_mod_right]
    · intro i hi
      rw [data,Nat.mod_eq_of_lt hi]

theorem endless (j : Int) (src : Word) (size : 24 ≤ span u) :
    Endless (cyclic j src u) j src u := by
  intro k
  constructor
  · apply tape_periodic size
    intro i
    rw [cyclic,if_pos (by omega),show (j-1-(j-1-↑i)).toNat = i by omega]
  · intro i hi
    simp [cyclic,show ¬(j+↑i < j) by omega,show j+↑i-j = ↑i by omega,Nat.testBit_and,hi]

theorem Endless.next {ticks : Nat} (h : Endless x j src u) (p : Pass u src dst ticks) :
    Endless (run x ticks) (j+↑ticks-↑(span u)) dst u := by
  intro k
  have init := h (k+1)
  rw [copies_succ] at init
  exact p.run init

theorem Endless.circuit {ticks : Nat} (h : Endless x j src u) (p : Pass u src src ticks)
    (k : Nat) :
    Endless (run x (ticks*k)) (j+↑(ticks*k)-↑(span u*k)) src u := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, run_add,
      show j+↑(ticks*k+ticks)-↑(span u*k+span u) =
        j+↑(ticks*k)-↑(span u*k)+↑ticks-↑(span u) by omega]
    exact ih.next p


theorem rotate_copies (u v : List Token) (k : Nat) :
    copies k (u++v) ++ u = u ++ copies k (v++u) := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies_succ,copies_succ,List.append_assoc,ih]
    simp only [List.append_assoc]

theorem Tape.shorten (h : Tape x j (u++v)) : Tape x j u := by
  induction u generalizing j with
  | nil => exact h.safe.1
  | cons c u ih =>
    rw [List.cons_append,Tape] at h
    exact ⟨h.1,ih h.2⟩

theorem Ready.shorten (h : Ready x j src (u++v)) : Ready x j src u :=
  ⟨h.tape.shorten,h.reg⟩

theorem Endless.rotate {ticks : Nat} (h : Endless x j src (u++v)) (p : Pass u src dst ticks) :
    Endless (run x ticks) (j+↑ticks-↑(span u)) dst (v++u) := by
  intro k
  have init := h (k+1)
  rw [copies_succ,List.append_assoc,← rotate_copies v u k] at init
  exact (p.run init).shorten

def flipAt (x : Row) (i : Int) : Row := fun z => if z = i then !x z else x z

theorem Tape.flip {i : Int} (h : Tape x j u) (hi : j ≤ i) :
    Tape (flipAt x i) j u := by
  induction u generalizing j with
  | nil =>
    obtain ⟨s,tape⟩ := h
    refine ⟨s,?_⟩
    intro k hk
    rw [tape k hk,flipAt,if_neg (by omega)]
  | cons c u ih =>
    rw [Tape] at h ⊢
    refine ⟨?_,ih h.2 (by omega)⟩
    intro k hk
    rw [h.1 k hk, flipAt,if_neg (by omega)]

def Word.flip (src : Word) (i : Nat) : Word := ⟨src.len, src.data ^^^ (2^i)⟩

theorem Ready.flip (h : Ready x j src u) (i : Nat) :
    Ready (flipAt x (j+i)) j (src.flip i) u := by
  refine ⟨h.tape.flip (by omega),?_⟩
  intro k hk
  simp only [Word.flip, Nat.testBit_xor,Nat.testBit_two_pow, flipAt, Int.add_right_inj,
    Int.ofNat_inj,h.reg k hk]
  by_cases eq : i = k
  · simp [eq]
  · simp [eq,Ne.symm eq]

theorem Endless.flip (h : Endless x j src u) (i : Nat) :
    Endless (flipAt x (j+i)) j (src.flip i) u := fun k => (h k).flip i

end Rule30.Channel
