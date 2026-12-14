import Rule30.CollisionMemory
import Rule30.Displacement

/-!
A variable-duration packet program followed by a switch tape.
A register reaching the tape can read a word selected by the duration
of its own computation. The program may end with any register state.
-/
namespace Rule30.Collision.Route
open Packet Plan.Packed Ruler Weighted
open Chain (Pair quietTape)

def Tape (x : Row) (j : Int) (w : List Pair) : List Op → Prop
  | [] => Chain.Tape x j w
  | c::cs => Has x (j-width c) (width c) (code c) ∧ Tape x (j-width c) w cs

variable {x : Row} {j : Int} {w : List Pair} {q : Q} {cs : List Op}

theorem Tape.shift {y : Row} (h : Tape x j w cs) (d : Int)
    (moved : ∀ i < j, y (i+d) = x i) : Tape y (j+d) w cs := by
  induction cs generalizing j with
  | nil => exact Chain.Tape.shift h d moved
  | cons c cs ih =>
    rw [Tape] at h ⊢
    constructor
    · intro i hi
      rw [h.1 _ hi, show j+d-↑(width c)+↑i = j-↑(width c)+↑i+d by omega, moved _ (by omega)]
    · rw [show j+d-↑(width c) = j-↑(width c)+d by omega]
      exact ih h.2 (fun i hi => moved i (by omega))

theorem Tape.safe (h : Tape x j w cs) (off : quietTape w) :
    Steady x j ∧ ∃ r, Has x (j-24) 24 (seam r) := by
  induction cs generalizing j with
  | nil => exact ⟨Chain.Tape.steady h off,2,Chain.Tape.last h⟩
  | cons c cs ih =>
    rw [Tape] at h
    obtain ⟨steady,r,tail⟩ := ih h.2
    have word := h.1
    rw [show j-↑(width c) = j-↑(width c)-24+↑(24:Nat) by omega] at word
    have both := tail.append word
    rw [Nat.add_comm] at both
    obtain ⟨last,stable⟩ := valid_tail both (join_ok r c)
    rw [show j-↑(width c)-24+↑(width c)=j-24 by omega] at last
    refine ⟨?_,extend r c,last⟩
    intro i hi
    by_cases lt : i < j-↑(width c)-24
    · exact steady i lt
    exact stable i (by omega) (by omega)

private theorem verify {s target n a t : Nat} (h : Tape x j w cs) (off : quietTape w)
    (last : Has x (j-24) 24 s) (input : Has x (j-24) n a)
    (ok : Weighted.verify s target n a t = true) :
    Tape (run x (12*t)) (j+↑(12*t)) w cs ∧
    Has (run x (12*t)) (j+↑(12*t)) 16 target := by
  induction t generalizing x j n a with
  | zero =>
    simp only [Weighted.verify,verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have reg := (Has.split (n:=24) (m:=16) (input.replace ok.1 ok.2)).2
    simpa [run] using And.intro h reg
  | succ t ih =>
    simp only [Weighted.verify,verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have mid := chunk_sound input 4 (by have := ok.1.1; omega)
    rw [show 3*4 = 12 by decide, show j-24+↑(12:Nat) = j+12-24 by omega] at mid
    have same := mid.replace ok.1.1 ok.1.2
    have moved : Tape (run x 12) (j+12) w cs := by
      apply h.shift 12
      intro i hi
      by_cases far : i < j-24
      · exact (h.safe off).1 i far
      have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rwa [show j+12-24+↑(i-(j-24)).toNat = i+12 by omega,
        show j-24+↑(i-(j-24)).toNat = i by omega] at eq
    rw [Nat.mul_succ, show 12*t+12 = 12+12*t by omega,run_add,Int.natCast_add,← Int.add_assoc]
    exact ih moved same mid ok.2

theorem forward {c : Op} (h : Tape x j w (c::cs)) (off : quietTape w)
    (reg : Has x j 16 (trit.state q)) :
    let y := run x (12*units c q)
    let k := j+↑(12*units c q)-width c
    Tape y k w cs ∧ Has y k 16 (trit.state (act c q)) := by
  rw [Tape] at h
  obtain ⟨r,last⟩ := (h.2.safe off).2
  have both := h.1.append (m:=16) (b:=trit.state q)
    (by rw [Int.sub_add_cancel];exact reg)
  have start := last.append (m:=width c+16) (b:=join 1 (width c) (code c) (trit.state q))
    (by rw [show j-↑(width c)-24+↑(24:Nat) = j-↑(width c) by omega];exact both)
  dsimp only
  rw [show j+↑(12*units c q)-↑(width c) = j-↑(width c)+↑(12*units c q) by omega]
  exact verify h.2 off last start (gates r c q)

/-- A program can end in a register, a displacement and an arbitrary
unread sequence of quiet memory words, all on the same orbit. -/
theorem execute (h : Tape x j w cs) (off : quietTape w)
    (reg : Has x j 16 (trit.state q)) :
    let y := run x (duration q cs)
    let k := j+↑(duration q cs)-cells cs
    Chain.Tape y k w ∧ Has y k 16 (trit.state (result q cs)) := by
  induction cs generalizing x j q with
  | nil => simpa only [cells,result,duration,run,Int.natCast_zero,Int.add_zero,Int.sub_zero] using
      And.intro h reg
  | cons c cs ih =>
    obtain ⟨a,b⟩ := forward h off reg
    dsimp only
    rw [duration,cells,result,run_add,
      show j+↑(12*units c q + duration (act c q) cs)-↑(width c+cells cs) =
        j+↑(12*units c q)-↑(width c)+↑(duration (act c q) cs)-↑(cells cs) by omega]
    exact ih a b

def bits (w : List Pair) : List Op → Int → Row
  | [],j => Chain.prefixWord w j
  | c::cs,j => fun i =>
    if i < j-width c then bits w cs (j-width c) i else (code c).testBit (i-(j-width c)).toNat

/-- Initializer with a B tail on each side. -/
def load (j : Int) (w : List Pair) (cs : List Op) (q : Q) : Row := fun i =>
  if i < j then bits w cs j i
  else if i < j+16 then (trit.state q).testBit (i-j).toNat else background (i-(j+16))

theorem prepare (j : Int) (w : List Pair) (cs : List Op) (q : Q) :
    Tape (load j w cs q) j w cs ∧ Has (load j w cs q) j 16 (trit.state q) := by
  constructor
  · have claim (cs : List Op) (j : Int) (x : Row)
        (h : ∀ i<j, x i = bits w cs j i) : Tape x j w cs := by
      induction cs generalizing j with
      | nil =>
        have prior (w : List Pair) (j : Int)
            (h : ∀ i<j, x i = Chain.prefixWord w j i) : Chain.Tape x j w := by
          induction w generalizing j with
          | nil => exact h
          | cons p w ih =>
            constructor
            · intro i hi
              rw [h _ (by omega),Chain.prefixWord];dsimp only;rw [if_neg (by omega),
                show (j-156+↑i-(j-156)).toNat=i by omega]
            apply ih
            intro i hi
            rw [h _ (by omega),Chain.prefixWord];dsimp only;rw [if_pos hi]
        exact prior _ _ h
      | cons c cs ih =>
        constructor
        · intro i hi
          rw [h _ (by omega),bits];dsimp only;rw [if_neg (by omega),
            show (j-↑(width c)+↑i-(j-↑(width c))).toNat=i by omega]
        apply ih
        intro i hi
        rw [h _ (by omega),bits];dsimp only;rw [if_pos hi]
    exact claim cs _ _ (fun i hi => if_pos hi)
  · intro i hi
    rw [load,if_neg (by omega),if_pos (by omega),show (j+↑i-j).toNat=i by omega]

theorem base (h : Tape x j w cs) : Chain.Tape x (j-cells cs) w := by
  induction cs generalizing j with
  | nil => simpa only [cells,Int.natCast_zero,Int.sub_zero] using h
  | cons c cs ih =>
    rw [cells,Int.natCast_add,← Int.sub_sub]
    exact ih h.2

theorem tails (j : Int) (w : List Pair) (cs : List Op) (q : Q) (i : Int) :
    (i < j-cells cs-156*↑w.length →
      load j w cs q i = background (i-(j-cells cs-156*↑w.length))) ∧
    (j+16 ≤ i → load j w cs q i = background (i-(j+16))) := by
  constructor
  · exact Chain.cut w [] (x:=load j w cs q) (j:=j-cells cs)
      (by rw [List.append_nil];exact base (prepare _ _ _ _).1) i
  · intro a
    rw [load,if_neg (by omega),if_neg (by omega)]

end Rule30.Collision.Route
