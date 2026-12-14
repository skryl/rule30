import Rule30.CollisionIndex

/-!
One register follows a sequence of physical two-entry lookups. Only its
current bit determines which of two disjoint input fields supplies the
next bit. A conditional delay converts that bit to part of an address.
-/
namespace Rule30.Collision.Branch
open Packet Plan.Packed Ruler
open Chain (Pair quietTape)

inductive Cmd where
  | arm (flag : Bool)
  | source (data : Bool)
  | table (low high : Bool)
  | lag
  | emit
  deriving DecidableEq, Repr

open Cmd

def width : Cmd → Nat
  | arm _ => 80
  | source _ | lag => 292
  | table _ _ => 326
  | emit => 284

/-- A zero bit is trit 2, a one bit is trit 1. Trit 0 starts the first read. -/
def state (b : Bool) : Weighted.Q := if b then 1 else 2

def code : Cmd → Nat
  | arm false => 0xfc710fc710fc710fc710
  | arm true => 0xfc710fc710fc710f9210
  | source false => 0xfc710fc7101c407101c43f1c40710fc7101c43f1c40710fc710fc7101c40710fc710fc710
  | source true => 0xfc710fc710fc7101c407101c43f1c407101c43f1c43f1c40710fc7101c40710fc710fc710
  | table a b =>
    0x3f1c43f1c407101c40710fc710fc7101c43f1c407101c43f1c40710fc710fc7101c40710fc710fc710 ^^^
      (if a then 0xe032f000380cbc000000000000000000000000000000000000000000 else 0) ^^^
      (if b then 0x380cbc0000000000000000000000000 else 0)
  | lag => 0xfc710fc7101c407101c40710fc7101c43f1c40710fc710fc710fc7101c40710fc710fc710
  | emit => 0xfc710fc7101c407101c43f1c43f1c40710fc7101c43f1c40710fc710fc710fc710fc710

def idle : Cmd → Bool
  | arm a => !a
  | _ => true

def out : Cmd → Bool → Bool
  | table a b,d => if d then b else a
  | emit,_ => true
  | _,d => d

def units : Cmd → Bool → Nat
  | arm _,_ => 4
  | source _,_ => 16
  | table _ _,_ => 18
  | lag,d => if d then 17 else 15
  | emit,d => if d then 16 else 15

def Quiet (cs : List Cmd) := ∀ c ∈ cs, idle c = true

theorem Quiet.tail {c : Cmd} {cs : List Cmd} (h : Quiet (c::cs)) : Quiet cs :=
  fun _ hi => h _ (List.mem_cons_of_mem _ hi)

theorem Quiet.cons {c : Cmd} {cs : List Cmd} (h : Quiet cs) (v : idle c=true) :
    Quiet (c::cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact v
  exact h x hx

theorem Quiet.append {cs ds : List Cmd} (h : Quiet cs) (k : Quiet ds) : Quiet (cs++ds) :=
  fun c hc => (List.mem_append.mp hc).elim (h c) (k c)

/-- The high choice uses sites 102 to 121, and the low choice uses
sites 170 to 223. The two sets of data cells are disjoint. -/
theorem independent (a b : Bool) (i : Fin 326) :
    (i.val<170 → (code (table a b)).testBit i.val=(code (table false b)).testBit i.val) ∧
    (122≤i.val → (code (table a b)).testBit i.val=(code (table a false)).testBit i.val) ∧
    (i.val<102 ∨ 223<i.val →
      (code (table a b)).testBit i.val=(code (table false false)).testBit i.val) := by
  decide +revert +kernel

private theorem join_ok (c : Cmd) (h : idle c=true) :
    let v := join 1 24 Chain.seam (code c)
    agree (width c) (evolve v 12) v = true ∧
    agree 24 (v >>> width c) Chain.seam = true := by
  cases c <;> decide +revert +kernel

private def test (c : Cmd) (q : Weighted.Q) (d : Bool) (t : Nat) :=
  Weighted.verify Chain.seam (trit.state (state d)) (24+(width c+16))
    (join 1 24 Chain.seam (join 1 (width c) (code c) (trit.state q))) t

private theorem gates (c : Cmd) (d : Bool) (h : idle c=true) :
    test c (state d) (out c d) (units c d)=true := by
  cases c <;> decide +revert +kernel

private theorem starts (d : Bool) : test (source d) 0 d 16=true := by
  decide +revert +kernel

/-- The rightmost command is first in the list. -/
def Tape (x : Row) (j : Int) (w : List Pair) : List Cmd → Prop
  | [] => Chain.Tape x j w
  | c::cs => Has x (j-width c) (width c) (code c) ∧ Tape x (j-width c) w cs

variable {x : Row} {j : Int} {w : List Pair} {q : Weighted.Q} {cs : List Cmd}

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

theorem Tape.safe (h : Tape x j w cs) (off : quietTape w) (rest : Quiet cs) :
    Weighted.Steady x j ∧ Has x (j-24) 24 Chain.seam := by
  induction cs generalizing j with
  | nil => exact ⟨Chain.Tape.steady h off,Chain.Tape.last h⟩
  | cons c cs ih =>
    rw [Tape] at h
    obtain ⟨steady,tail⟩ := ih h.2 rest.tail
    have word := h.1
    rw [show j-↑(width c) = j-↑(width c)-24+↑(24:Nat) by omega] at word
    have both := tail.append word
    rw [Nat.add_comm] at both
    obtain ⟨last,stable⟩ := Weighted.valid_tail both (join_ok c (rest c (by simp)))
    rw [show j-↑(width c)-24+↑(width c)=j-24 by omega] at last
    refine ⟨?_,last⟩
    intro i hi
    by_cases lt : i < j-↑(width c)-24
    · exact steady i lt
    exact stable i (by omega) (by omega)

private theorem verify {s target n a t : Nat} (h : Tape x j w cs)
    (off : quietTape w) (rest : Quiet cs)
    (last : Has x (j-24) 24 s) (input : Has x (j-24) n a)
    (ok : Weighted.verify s target n a t = true) :
    Tape (run x (12*t)) (j+↑(12*t)) w cs ∧
    Has (run x (12*t)) (j+↑(12*t)) 16 target := by
  induction t generalizing x j n a with
  | zero =>
    simp only [Weighted.verify,Weighted.verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have reg := (Has.split (n:=24) (m:=16) (input.replace ok.1 ok.2)).2
    simpa [run] using And.intro h reg
  | succ t ih =>
    simp only [Weighted.verify,Weighted.verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have mid := Weighted.chunk_sound input 4 (by have := ok.1.1; omega)
    rw [show 3*4 = 12 by decide, show j-24+↑(12:Nat) = j+12-24 by omega] at mid
    have same := mid.replace ok.1.1 ok.1.2
    have moved : Tape (run x 12) (j+12) w cs := by
      apply h.shift 12
      intro i hi
      by_cases far : i < j-24
      · exact (h.safe off rest).1 i far
      have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rwa [show j+12-24+↑(i-(j-24)).toNat = i+12 by omega,
        show j-24+↑(i-(j-24)).toNat = i by omega] at eq
    rw [Nat.mul_succ, show 12*t+12 = 12+12*t by omega,run_add,Int.natCast_add,← Int.add_assoc]
    exact ih moved same mid ok.2

private theorem consume {c : Cmd} {d : Bool} {t : Nat} (h : Tape x j w (c::cs))
    (off : quietTape w) (rest : Quiet cs)
    (reg : Has x j 16 (trit.state q)) (gate : test c q d t=true) :
    let y := run x (12*t)
    let k := j+↑(12*t)-width c
    Tape y k w cs ∧ Has y k 16 (trit.state (state d)) := by
  rw [Tape] at h
  have last := (h.2.safe off rest).2
  have both := h.1.append (m:=16) (b:=trit.state q)
    (by rw [Int.sub_add_cancel];exact reg)
  have start := last.append (m:=width c+16) (b:=join 1 (width c) (code c) (trit.state q))
    (by rw [show j-↑(width c)-24+↑(24:Nat) = j-↑(width c) by omega];exact both)
  dsimp only
  rw [show j+↑(12*t)-↑(width c) = j-↑(width c)+↑(12*t) by omega]
  exact verify h.2 off rest last start gate

/-- A set flag loads the data immediately to its left. The register
now distinguishes the two possible choices for subsequent tables. -/
theorem activate {d : Bool} (h : Tape x j w (arm true::source d::cs))
    (off : quietTape w) (rest : Quiet cs) :
    Tape (run x 192) (j-180) w cs ∧
    Has (run x 192) (j-180) 16 (trit.state (state d)) := by
  have mark : Has x (j-80) 16 (trit.state 0) :=
    h.1.replace (by decide) (by decide +kernel)
  have a := consume h.2 off rest mark (starts d)
  rw [show j-180=j-↑(width (arm true))+↑(12*16:Nat)-↑(width (source d)) by
    rw [width,width];omega]
  exact a

/-- The current bit reads the selected entry of a table. The output
has the same encoding as the input and can select the next entry. -/
theorem next {d : Bool} {c : Cmd} (h : Tape x j w (c::cs)) (off : quietTape w)
    (rest : Quiet (c::cs)) (reg : Has x j 16 (trit.state (state d))) :
    let y := run x (12*units c d)
    let k := j+↑(12*units c d)-width c
    Tape y k w cs ∧ Has y k 16 (trit.state (state (out c d))) :=
  consume h off rest.tail reg (gates c d (rest c (by simp)))

def cells : List Cmd → Nat
  | [] => 0
  | c::cs => width c + cells cs

def duration (d : Bool) : List Cmd → Nat
  | [] => 0
  | c::cs => 12*units c d + duration (out c d) cs

def result (d : Bool) : List Cmd → Bool
  | [] => d
  | c::cs => result (out c d) cs

theorem execute {d : Bool} {ds : List Cmd} (h : Tape x j w (cs++ds)) (off : quietTape w)
    (rest : Quiet (cs++ds)) (reg : Has x j 16 (trit.state (state d))) :
    let y := run x (duration d cs)
    let k := j+↑(duration d cs)-cells cs
    Tape y k w ds ∧ Has y k 16 (trit.state (state (result d cs))) := by
  induction cs generalizing x j d with
  | nil => simpa only [cells,result,duration,run,Int.natCast_zero,Int.add_zero,Int.sub_zero] using
      And.intro h reg
  | cons c cs ih =>
    rw [List.cons_append] at h rest
    obtain ⟨a,b⟩ := next h off rest reg
    dsimp only
    rw [duration,cells,result,run_add,
      show j+↑(12*units c d + duration (out c d) cs)-↑(width c+cells cs) =
        j+↑(12*units c d)-↑(width c)+↑(duration (out c d) cs)-↑(cells cs) by omega]
    exact ih a rest.tail b

end Rule30.Collision.Branch
