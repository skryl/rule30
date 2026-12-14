import Rule30.Motion

/-!
A moving register can turn around. The outbound motion takes ten ticks
per site to the right. A six-tick turn followed by a fourteen-tick
return step shifts the origin eight sites left and negates the data.
Every further fourteen-tick step moves six sites left and negates again.
-/
namespace Rule30.ReturnMemory
open Motion Center Center.Masks Center.Reverse Center.Cycle

def forward := words 10 509 0
def turn := words 6 29 0
def back := words 14 12375 8080

def join : List Bool := [false,false,true,true,true,false,true,false]
def hop : List Bool := [false,false,false,true,true,false]

def outgoing (b : Bool) :=
  if b then 2^4521 else repeatBlock 16 (2^3+2^5+2^13) 9

private def endOut (b : Bool) :=
  if b then repeatBlock 16384 (2^9043) 3
  else repeatBlock 32 (2^7+2^11+2^27) 12

def incoming (b : Bool) :=
  let words := if b then [87,215,599,983,1111,1751,2135,3031,3159,3287,3671,
    4183,4311,4695,5079,5207,5847,6359,6743,7127,7255,7767]
    else [130,1666,3202,3714,4226,5762,6274,7298,7810]
  words.foldl (fun u k => u ||| (2^k)) 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem check_out : ∀ b : Bool,
    let w := repeatBlock (2^13) (outgoing b) 4
    w &&& scan 17 (endOut b) forward=w ∧
    endOut b &&& zeroes 17 0=0 ∧
    compact 16 (endOut b >>> 1) 16=repeatBlock (2^13) (outgoing b) 3 ∧
    (outgoing b).testBit (4521+4*(!b).toNat)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem check_in : ∀ b : Bool,
    let entry := scan 13 (incoming (!b)) back
    outgoing b &&& scan 13 (pins entry join) turn=outgoing b ∧
    incoming b &&& pins entry hop=incoming b ∧
    incoming b &&& Latched.target b=incoming b ∧
    incoming b &&& mask 13 false b=incoming b := by decide +kernel

def Out (x : Row) (j : Int) (b : Bool) := Member x j 13 (outgoing b)
def In (x : Row) (j : Int) (b : Bool) := Member x j 13 (incoming b)

def launch (y : Tape) := code (skip y) forward
def reverseAt (y : Tape) := code (place (code y back) join) turn
def carry (y : Tape) := place (code y back) hop

variable {x : Row} {j : Int} {b : Bool} {y : Tape}

theorem Out.right (h : Out x j b) (p : Left x j (launch y)) (high : y 0=true) :
    Left (run x 10) (j+1) y ∧ Out (run x 10) (j+1) b := by
  have low (z : Row) (i : Int) (n : Nat) (le : 13≤n) :
      word z i n % (2^13)=word z i 13 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases lt : k<13
    · rw [decide_eq_true lt,Bool.true_and,word_bit _ _ lt,word_bit _ _ (by omega)]
    rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
  have a : Member x j 17 (repeatBlock (2^13) (outgoing b) 4) := by
    rw [Member,repeat_bit,low _ _ _ (by decide),decide_eq_true
      (show word x (j+1) 17<2^13*2^4 from short _ _ 17),Bool.true_and]
    exact h
  unfold launch at p
  have r := p.execute (by decide : 0<17) (restrict a (check_out b).1)
  change Left (run x 10) j (skip y) ∧ Member (run x 10) j 17 (endOut b) at r
  obtain ⟨l,m⟩ := r
  have e : run x 10 (j+1)=true := by
    have k := congrArg (fun a => Nat.testBit a (word (run x 10) (j+1) 17)) (check_out b).2.1
    have v : (word (run x 10) (j+1) 17).testBit 0=run x 10 (j+1) := by
      simpa using word_bit (run x 10) (j+1) (show 0<17 by decide)
    unfold Member at m
    simp only [Nat.testBit_and,m,zeroes_bit (show 0<17 by decide) (short _ _ _),
      v,Nat.zero_testBit,Bool.true_and] at k
    simpa using k
  refine ⟨l.shift (e.trans high.symm),?_⟩
  have z : Member (run x 10) (j+1) 16 (repeatBlock (2^13) (outgoing b) 3) := by
    rw [Member,←(check_out b).2.2.1,compact_even _ (short _ _ _),Nat.testBit_shiftRight]
    rw [Member,word,e] at m
    exact m
  rw [Member,repeat_bit,low _ _ _ (by decide),decide_eq_true
    (show word (run x 10) (j+1+1) 16<2^13*2^3 from short _ _ 16),Bool.true_and] at z
  exact z

theorem Out.bend (h : Out x j b) (p : Left x j (reverseAt y)) :
    Left (run x 20) (j-8) y ∧ In (run x 20) (j-8) (!b) := by
  unfold reverseAt at p
  obtain ⟨a,d⟩ := p.execute (by decide : 0<13) (restrict h (check_in b).1)
  obtain ⟨c,e⟩ := a.attach d
  rw [show 20=6+14 by rfl,run_add]
  exact c.execute (by decide : 0<13) e

theorem In.left (h : In x j b) (p : Left x j (carry y)) :
    Left (run x 14) (j-6) y ∧ In (run x 14) (j-6) (!b) := by
  unfold carry at p
  obtain ⟨c,e⟩ := p.attach (restrict h (check_in b).2.1)
  exact c.execute (by decide : 0<13) e

theorem In.landed {z : Row} (h : In z 0 b)
    (p : Left z 0 (fun i => Latched.col i 0)) : Latched.Ready z b 0 := by
  apply Latched.enter _ (restrict h (check_in b).2.2.1)
  intro i
  simpa using p i

private theorem bit (m : Member x j 13 (mask 13 false b)) : x (j+1)=b := by
  have e : (word x (j+1) 13).testBit 0=x (j+1) := by
    simpa using word_bit x _ (show 0<13 by decide)
  unfold Member at m
  cases b <;> simp only [mask,if_true,if_false,Bool.false_eq_true,full_bit,decide_eq_true (short _ _ _),
    zeroes_bit (show 0<13 by decide) (short _ _ _),Nat.testBit_xor,e] at m <;> simpa using m

theorem In.value (h : In x j b) : x (j+1)=b := bit (restrict h (check_in b).2.2.2)

private def prefixAB := words 2 1 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem early : ∀ b : Bool,
    outgoing b &&& scan 13 (mask 13 false b) prefixAB=outgoing b := by decide +kernel

theorem Out.value (h : Out x j b) (p : Left x j (launch y)) :
    run x 2 (j+1)=b := by
  have q : Left x j (code (code (skip y) (forward.drop 2)) prefixAB) := p
  exact bit (q.execute (by decide : 0<13) (restrict h (early b))).2

theorem start (e : ∀ i : Int, 1≤i → i≤13 → x (j+i)=RightMemory.payload b i) :
    Out x j b := by
  have m : word x (j+1) 13=4521+4*(!b).toNat := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases lt : k<13
    · rw [word_bit _ _ lt,Int.add_assoc,e _ (by omega) (by omega),RightMemory.payload]
      congr 1
      omega
    have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt lt)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) h),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases b <;> decide) h)]
  rw [Out,Member,m]
  exact (check_out b).2.2.2

end Rule30.ReturnMemory
