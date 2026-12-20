import Rule30.LampStopLoomResult

/-!
At the terminal trit arrival, a new bit is generated at site 7.
Changing only that bit on a comparison run two ticks after arrival
reverses the persistent decision. The calculation allows every
continuation of the incoming 16-cell register.
-/
namespace Rule30.LampStop.Loom
open Packet TritLatch Latched Center Center.Reverse Center.Cycle
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 32000

def toggle (x : Row) : Row := fun i => if i=7 then !x i else x i
def fragment (b : Bool) := evolve (Plan.Packed.join 1 2 2 (trit.state (stateBit b))) 2
def input (b : Bool) := (fragment b ^^^ 64) &&& (2^13-1)
def tail := linker.drop 2

theorem single (x : Row) (i : Int) : toggle x i≠x i ↔ i=7 := by
  by_cases h : i=7 <;> simp [toggle,h]

variable {x : Row} {b : Bool} {t : Nat}

theorem packed (p : Program x linker) (h : Has x 1 16 (trit.state (stateBit b))) :
    Has (run x 2) 1 13 (fragment b) := by
  obtain ⟨e,_⟩ := convert p h
  have a : x 0=true := (e 0 (by decide)).1
  have g : step x 0=true := (e 1 (by decide)).1
  rw [step,a,localRule,Bool.true_or] at g
  have q : x (-1)=false := by simpa using g
  have u : Has x (-1) 2 2 := by
    rintro (_|_|i) l
    · exact q.symm
    · exact a.symm
    omega
  exact (u.append (m:=16) (b:=trit.state (stateBit b)) h).after 2 (by decide)

theorem generate (p : Program x linker) (h : Has x 1 16 (trit.state (stateBit b))) :
    x 7=false ∧ step x 7=false ∧ run x 2 7=(!b) := by
  have a := h 6 (by decide)
  have e := (h.after (m:=14) 1 (by decide)) 5 (by decide)
  have q := (packed p h) 6 (by decide)
  change _=x 7 at a
  change _=step x 7 at e
  change _=run x 2 7 at q
  rw [←a,←e,←q]
  cases b <;> decide +kernel

private theorem packedPrefix (h : Has x 1 13 (fragment b)) :
    word (toggle x) (0+1) 13=input b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [input,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases l : i<13
  · rw [word_bit _ _ l,decide_eq_true l,Bool.and_true,Nat.testBit_xor,
      show (64:Nat)=2^6 by decide,Nat.testBit_two_pow,h i l]
    simp only [toggle,Int.zero_add]
    by_cases m : i=6
    · subst i;simp
    simp [Ne.symm m,show (1:Int)+i≠7 by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
    (Nat.pow_le_pow_right (by decide) (by omega))),decide_eq_false l,Bool.and_false]

set_option maxHeartbeats 9000000 in
private theorem check : ∀ b : Bool,
    (guard (target (!b)) tail).testBit (input b)=true := by decide +kernel

theorem enterTail (p : Program x linker) (h : Has x 1 16 (trit.state (stateBit b))) :
    let y := toggle (run x 2)
    Program y tail ∧ Emits y tail ∧ Ready (run y 19) (!b) 0 := by
  obtain ⟨e,_⟩ := convert p h
  have g := p.skip (n:=2) (fun j l => (e j (by change j<21;omega)).2) (by decide)
  have u : Program (toggle (run x 2)) tail := by
    intro j
    rw [toggle,if_neg (by omega)]
    exact g j
  have v : Member (toggle (run x 2)) 0 13 (guard (target (!b)) tail) := by
    rw [Member,packedPrefix (packed p h)]
    exact check _
  obtain ⟨a,d,f⟩ := guarded u v
  exact ⟨u,a,enter d f⟩

end Rule30.LampStop.Loom
