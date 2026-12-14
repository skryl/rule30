import Rule30.ForkPlan

/-!
The incoming bit selects two different paths. At the branch a true
input presents an outgoing register eight sites to the right of the
alternative incoming register. After ten more ticks both paths provide
the inverted bit at a common site with a free continuation tape.
-/
namespace Rule30.Fork
open Motion ReturnMemory Reflect Center Center.Cycle Center.Masks Center.Reverse
open FastReturn (rail glide shoulder)

private def low := Op.tick false false
private def sense := Op.tick false true
private def high := Op.tick true false
private def zero := Op.take false
private def one := Op.take true

def script : List Op := [one,zero,zero,
  low,low,zero,low,zero,high,low,sense,sense,sense,high,zero,low,one,high,low,high,high]

def tape (y : Tape) := load (rail y 1) script

def rightMask : Nat := 2^3526 ||| 2^7622

def leftMask : Nat := 2^3671 ||| 2^7767

def alternatives (b : Bool) := if b then rightMask else leftMask

structure Mid (x : Row) (j : Int) (b : Bool) (y : Tape) : Prop where
  controller : Left x j (rail y 1)
  data : Member x j 13 (alternatives b)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem select_ok : ∀ b : Bool, incoming b &&& test (alternatives b) script=
    incoming b := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem next_ok : rightMask &&& pins (scan 13 (incoming false) glide) shoulder=
    rightMask := by decide +kernel

variable {x : Row} {j : Int} {b : Bool} {y : Tape}

theorem select (p : Live x j b (tape y)) : Mid (run x 14) (j-7) b y := by
  have e := execute p.left (restrict p.data (select_ok b))
  exact ⟨e.1,e.2⟩

private theorem included : leftMask &&& incoming true=leftMask := by decide +kernel

theorem Mid.back (p : Mid x j false y) : In x j true :=
  restrict (show Member x j 13 leftMask from p.data) included

theorem Mid.resume (p : Mid x j b y) : Live (run x 10) (j-6) (!b) y := by
  cases b with
  | false =>
    have r := FastReturn.next p.back p.controller
    exact ⟨r.1,r.2⟩
  | true =>
    have r := p.controller
    rw [rail] at r
    obtain ⟨a,h⟩ := r.attach (restrict (show Member x j 13 rightMask from p.data) next_ok)
    have e := a.execute (by decide : 0<13) h
    exact ⟨e.1,e.2⟩

theorem resume (p : Live x j b (tape y)) :
    Live (run x 24) (j-13) (!b) y := by
  rw [show 24=14+10 by rfl,run_add,show j-13=j-7-6 by omega]
  exact (select p).resume

theorem Mid.values (p : Mid x j b y) :
    let w := word x (j+1) 13
    if b then w=3526 ∨ w=7622 else w=3671 ∨ w=7767 := by
  have h := p.data
  cases b <;> simp only [Member,alternatives,rightMask,leftMask,if_true,if_false,
    Bool.false_eq_true,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
    decide_eq_true_eq] at h ⊢ <;> omega

private theorem smaller (x : Row) (j : Int) (n : Nat) (hn : n≤13) :
    word x j n=word x j 13%(2^n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases lt : i<n
  · rw [word_bit _ _ lt,decide_eq_true lt,Bool.true_and,word_bit _ _ (by omega)]
  rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem Mid.payload (p : Mid x j b y) :
    word x (j+1) 12=(if b then 3526 else 3671) := by
  rw [smaller _ _ _ (by decide)]
  cases b <;> have h := p.values <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢
  all_goals rcases h with h|h <;> rw [h] <;> decide

theorem Mid.front (p : Mid x j true y) : word x (j+1) 8=198 := by
  rw [smaller _ _ _ (by decide)]
  have h : word x (j+1) 13=3526 ∨ word x (j+1) 13=7622 := p.values
  rcases h with h|h <;> rw [h] <;> decide

theorem Mid.read (p : Mid x j b y) : x (j+1)=(!b) := by
  cases b
  · exact p.back.value
  have h := word_bit x (j+1) (show 0<8 by decide)
  rw [p.front,Int.natCast_zero,Int.add_zero] at h
  exact h.symm

theorem Mid.out_iff (p : Mid x j b y) : Out x (j+8) false ↔ b=true := by
  have e : word x (j+8+1) 13%16=(word x (j+1) 13 >>> 8)%16 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 16=2^4 by rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases lt : i<4
    · rw [word_bit _ _ (by omega),Nat.testBit_shiftRight,word_bit _ _ (by omega),
        show j+8+1+i=j+1+↑(8+i:Nat) by omega]
    rw [decide_eq_false lt,Bool.false_and,Bool.false_and]
  rw [Out,Member,outgoing,if_neg (by decide),repeat_bit,e,
    decide_eq_true (show word x (j+8+1) 13<16*2^9 from short _ _ 13),Bool.true_and]
  cases b <;> have h := p.values <;> simp only [Bool.false_eq_true,if_false,if_true] at h
  all_goals rcases h with h|h <;> rw [h] <;> decide

theorem Mid.out (p : Mid x j true y) : Out x (j+8) false := p.out_iff.mpr rfl

private theorem prefixEq : ∀ i : Fin 10, code (fun _ => false) forward i.val=
    if i.val<8 then (198:Nat).testBit (7-i.val) else true := by decide +kernel

theorem Mid.launch (p : Mid x j true y) :
    ∃ v : Tape, v 0=true ∧ Left x (j+8) (ReturnMemory.launch v) := by
  let z : Tape := fun i => x (j+8-i)
  have common : FastReturn.Agree z (code (fun _ => false) forward) forward.length := by
    intro i hi
    change i<10 at hi
    rw [prefixEq ⟨i,hi⟩]
    by_cases lt : i<8
    · rw [if_pos lt,←p.front,word_bit _ _ (by omega),show j+1+↑(7-i:Nat)=j+8-i by omega]
    rw [if_neg lt]
    change x (j+8-i)=_
    rw [show j+8-i=j-↑(i-8:Nat) by omega,p.controller]
    have u : i-8=0 ∨ i-8=1 := by omega
    rcases u with e|e <;> rw [e] <;> rfl
  obtain ⟨u,hu⟩ := expand common
  exact ⟨push true u,rfl,fun i => congrFun hu i⟩

theorem Mid.positive (p : Mid x j true y) :
    Out x (j+8) false ∧ run x 2 (j+9)=false ∧ Out (run x 10) (j+9) false := by
  obtain ⟨v,q,l⟩ := p.launch
  rw [show j+9=j+8+1 by omega]
  exact ⟨p.out,p.out.value l,(p.out.right l q).2⟩

theorem Mid.path (p : Mid x j b y) :
    (In x j true ↔ b=false) ∧ (word x (j+1) 8=198 ↔ b=true) := by
  cases b with
  | false =>
    refine ⟨⟨fun _ => rfl,fun _ => p.back⟩,⟨?_,fun h => by contradiction⟩⟩
    intro u
    have h := word_bit x (j+1) (show 0<8 by decide)
    rw [u,Int.natCast_zero,Int.add_zero,p.read] at h
    contradiction
  | true =>
    refine ⟨⟨?_,fun h => by contradiction⟩,⟨fun _ => rfl,fun _ => p.front⟩⟩
    intro u
    have e := u.value
    rw [p.read] at e
    contradiction

end Rule30.Fork
