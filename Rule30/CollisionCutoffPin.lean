import Rule30.CollisionCutoffInput

/-! After two packets of each Lace comparison, one physical site
holds the first operand. Either next instruction accepts a change
of that single site in both directions with arbitrary eastern data. -/
namespace Rule30.Collision.Cutoff.Lace
open Packet Plan.Packed Ruler Weighted
open Chain (Pair quietTape)
open Route (Tape)
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def phase (a : Bool) : Q := if a then 1 else 0
def read (b : Bool) : Op := if b then minus else 2
def final (b : Bool) : Op := if b then 1 else minus
def set (x : Row) (j : Int) (p : Bool) : Row := fun i => if i=j+8 then p else x i
def altered (a p : Bool) := trit.state (phase a) ^^^ (if a=p then 0 else 256)

private theorem passes (a p b : Bool) (r : Fin 3) :
    Weighted.verify (seam r) (trit.state (act (read b) (phase p)))
      (24+(width (read b)+16))
      (Plan.Packed.join 1 24 (seam r)
        (Plan.Packed.join 1 (width (read b)) (code (read b)) (altered a p)))
      (units (read b) (phase p))=true := by
  decide +revert +kernel

variable {x : Row} {j : Int} {w : List Pair} {q : Q} {cs : List Op} {a b : Bool}

theorem peel (u v : List Op) (h : Tape x j w (u++v)) (off : quietTape w)
    (g : Has x j 16 (trit.state q)) :
    let y := run x (duration q u)
    let k := j+↑(duration q u)-↑(cells u)
    Tape y k w v ∧ Has y k 16 (trit.state (result q u)) := by
  induction u generalizing x j q with
  | nil => simpa only [cells,result,duration,run,Int.natCast_zero,Int.add_zero,Int.sub_zero] using
      And.intro h g
  | cons c u ih =>
    rw [List.cons_append] at h
    obtain ⟨m,n⟩ := Route.forward h off g
    dsimp only
    rw [duration,cells,result,run_add,
      show j+↑(12*units c q + duration (act c q) u)-↑(width c+cells u) =
        j+↑(12*units c q)-↑(width c)+↑(duration (act c q) u)-↑(cells u) by omega]
    exact ih m n

theorem operand (g : Has x j 16 (trit.state (phase a))) : x (j+8)=a :=
  (g 8 (by decide)).symm.trans ((by decide +kernel :
    ∀c,(trit.state (phase c)).testBit 8=c) a)

theorem install (p : Bool) (g : Has x j 16 (trit.state (phase a))) :
    Has (set x j p) j 16 (altered a p) := by
  intro i h
  have e : ∀c d,∀k : Fin 16,(altered c d).testBit k.val=
      (if k.val=8 then d else (trit.state (phase c)).testBit k.val) := by decide +kernel
  rw [e a p ⟨i,h⟩,set,g i h]
  dsimp only
  split <;> split <;> first | rfl | omega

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

theorem single (p : Bool) (h : Tape x j w (read b::cs)) (off : quietTape w)
    (g : Has x j 16 (trit.state (phase a))) :
    let y := run (set x j p) (12*units (read b) (phase p))
    let k := j+↑(12*units (read b) (phase p))-width (read b)
    Tape y k w cs ∧ Has y k 16 (trit.state (act (read b) (phase p))) := by
  have z : Tape (set x j p) j w (read b::cs) := by
    simpa using h.shift 0 (y:=set x j p) (by
      intro i l
      rw [set,Int.add_zero,if_neg (by omega)])
  rw [Route.Tape] at z
  obtain ⟨r,last⟩ := (z.2.safe off).2
  have both := z.1.append (m:=16) (b:=altered a p)
    (by rw [Int.sub_add_cancel];exact install p g)
  have start := last.append (m:=width (read b)+16)
    (b:=Plan.Packed.join 1 (width (read b)) (code (read b)) (altered a p))
    (by rw [show j-↑(width (read b))-24+↑(24:Nat)=j-↑(width (read b)) by omega];exact both)
  dsimp only
  rw [show j+↑(12*units (read b) (phase p))-↑(width (read b)) =
    j-↑(width (read b))+↑(12*units (read b) (phase p)) by omega]
  exact verify z.2 off last start (passes a p b r)

end Rule30.Collision.Cutoff.Lace
