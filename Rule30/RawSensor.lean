import Rule30.ForkEncoding

/-!
Load the complement of a single unrestricted site into the return
register. The entire suffix beyond that site is free. A six-tick
preparation exposes a fresh physical bit beside an outgoing register.
-/
namespace Rule30.Sensor
open Motion ReturnMemory Reflect Center Center.Cycle Center.Masks Center.Reverse

def pad : List Bool := [false,true,true,false,false,true,false,true,false,false,false,false]

def readout := words 16 52437 13090

def receiver (y : Tape) := place (code y readout) pad

def expose := words 6 31 0

def sensor (y : Tape) := code (receiver y) expose

set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
private theorem read_ok : ∀ b : Bool,
    (scan 13 (incoming (!b)) readout).testBit (1616+4096*b.toNat)=true :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem expose_ok : ∀ b : Bool, outgoing b &&&
    scan 13 (if b then mask 13 false true else 2^8192-1) expose=
    outgoing b := by decide +kernel

variable {x : Row} {j : Int} {y : Tape} {b : Bool}

theorem raw (p : Left x j (receiver y)) :
    Live (run x 16) (j-12) (!(x (j+1))) y := by
  have left : Left x (j-12) (code y readout) := by
    intro n
    rw [show j-12-n=j-↑(n+12:Nat) by omega,p]
    rw [show n+12=n+1+1+1+1+1+1+1+1+1+1+1+1 by omega]
    rfl
  have value : word x (j-12+1) 13=1616+4096*(x (j+1)).toNat := by
    have e (i : Nat) (hi : i<12) :
        x (j-12+1+i)=(1616:Nat).testBit i := by
      rw [show j-12+1+i=j-↑(11-i:Nat) by omega,p]
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
      | _+12 => omega
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i<13
    · rw [word_bit _ _ lt]
      by_cases small : i<12
      · rw [e _ small]
        have a : ∀ b : Bool, ∀ i : Fin 12, (1616:Nat).testBit i.val=
            (1616+4096*b.toNat).testBit i.val := by decide +kernel
        exact a _ ⟨i,small⟩
      rw [show j-12+1+i=j+1 by omega,show i=12 by omega]
      cases x (j+1) <;> decide
    have ub : 1616+4096*(x (j+1)).toNat<2^13 := by cases x (j+1) <;> decide
    have a := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) a),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ub a)]
  have good : Member x (j-12) 13 (scan 13 (incoming (!(x (j+1)))) readout) := by
    rw [Member,value]
    exact read_ok _
  have e := left.execute (by decide : 0<13) good
  exact ⟨e.1,e.2⟩

def sample (x : Row) (j : Int) := run x 6 (j+1)

theorem exposed (p : Left x j (sensor y)) (d : Out x j b) :
    Left (run x 6) j (receiver y) := by
  exact (p.execute (by decide : 0<13) (restrict d (expose_ok b))).1

theorem high (p : Left x j (sensor y)) (d : Out x j true) : sample x j=true := by
  have m : Member (run x 6) j 13 (mask 13 false true) :=
    (p.execute (by decide : 0<13) (restrict d (expose_ok true))).2
  have h : (word (run x 6) (j+1) 13).testBit 0=run x 6 (j+1) := by
    simpa using word_bit (run x 6) (j+1) (show 0<13 by decide)
  unfold Member at m
  simp only [mask,if_true,if_false,Bool.false_eq_true,full_bit,decide_eq_true (short _ _ _),
    zeroes_bit (show 0<13 by decide) (short _ _ _),Nat.testBit_xor,h] at m
  simpa [sample] using m

theorem sense (p : Left x j (sensor y)) (d : Out x j b) :
    Live (run x 22) (j-12) (!(sample x j)) y := by
  rw [show 22=6+16 by rfl,run_add]
  exact raw (exposed p d)

end Rule30.Sensor
