import Rule30.CenterCycle
import Rule30.Simulation

namespace Rule30.RightMemory
open Center Center.Cycle Center.Masks Center.Reverse

def command := 509
def response (b : Bool) := if b then 85 else 1

private def zone (b : Bool) :=
  if b then repeatBlock 8192 (2^4521) 3
  else repeatBlock 16 (2^3+2^5+2^13) 12

private def finish (b : Bool) :=
  if b then repeatBlock 16384 (2^9043) 3
  else repeatBlock 32 (2^7+2^11+2^27) 12

private def scan (b : Bool) : Nat → Nat
  | 0 => finish b
  | n+1 =>
    let t := 10-(n+1)
    mask 17 false ((response b).testBit t) &&&
      pre 17 (command.testBit t) (scan b n)

private def initialWord (b : Bool) := 4521+4*(!b).toNat

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem check : ∀ b : Bool,
    let w := repeatBlock (2^16) (zone b) 1
    w &&& scan b 10=w ∧
    finish b &&& zeroes 17 0=0 ∧
    compact 16 (finish b >>> 1) 16=zone b ∧
    (zone b).testBit (initialWord b)=true := by
  decide +kernel


private def previous (p : Nat × Nat) :=
  let u := (p.1 >>> 1) ^^^ (p.1 ||| p.2)
  (u ^^^ ((u &&& 1) <<< 9),p.1)

def state : Nat → Nat × Nat
  | 0 => (command,response false)
  | n+1 => previous (state n)

def col (n t : Nat) := (state n).1.testBit t

private theorem inverse (n t : Nat) (ht : t<10) :
    col (n+1) t=localRule (if t=9 then col (n+1) 0 else col n (t+1))
      (col n t) ((state n).2.testBit t) := by
  simp only [col,state,previous,localRule]
  by_cases last : t=9
  · subst t
    simp only [if_true,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_and]
    -- The site-to-site seam wraps to time zero in the new column.
    have z : (state n).1.testBit 10=false := by
      have aux (m i : Nat) (hi : 10≤i) :
          (state m).1.testBit i=false ∧ (state m).2.testBit i=false := by
        induction m generalizing i with
        | zero =>
          exact ⟨Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show command<2^10 by decide)
            (Nat.pow_le_pow_right (by decide) hi)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show response false<2^10 by decide)
            (Nat.pow_le_pow_right (by decide) hi))⟩
        | succ m ih =>
          have skip : (1:Nat).testBit (i-9)=false := Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (show 1<2^1 by decide)
              (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [state]
          simp only [previous,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
            Nat.testBit_and,Nat.testBit_or,(ih i hi).1,(ih i hi).2,
            (ih (1+i) (by omega)).1,
            skip]
          simp
      exact (aux n 10 (by decide)).1
    simp only [Nat.testBit_shiftRight,show 1+9=10 by decide,z,
      show (1:Nat).testBit (9-9)=true by decide,
      decide_eq_true (show 9≤9 by decide),decide_eq_false (show ¬9≤0 by decide),
      Bool.true_and,Bool.and_true,Bool.false_and,Bool.xor_false,Bool.false_xor,
      Nat.testBit_or]
    exact Bool.xor_comm _ _
  simp only [if_neg last,Nat.testBit_xor,Nat.testBit_shiftLeft,
    decide_eq_false (show ¬9≤t by omega),Bool.false_and,Bool.xor_false,
    Nat.testBit_shiftRight,Nat.add_comm 1 t,Nat.testBit_or]

theorem repeats (n : Nat) (hn : 1≤n) : state (n+101)=state n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    rw [← Nat.add_assoc,Nat.succ_add]
    exact congrArg previous ih

def Left (x : Row) (j : Int) (t : Nat) :=
  ∀ n : Nat, x (j-n)=col n t

def Ready (x : Row) (j : Int) (b : Bool) := Left x j 0 ∧ Member x j 16 (zone b)

private def Active (x : Row) (j : Int) (b : Bool) (t : Nat) :=
  Left x j t ∧ Member x j 17 (scan b (10-t))

variable {x : Row} {j : Int} {b : Bool} {t : Nat}

private theorem Left.step_at (l : Left x j t) (r : x (j+1)=(response b).testBit t)
    (lt : t<10) (n : Nat) :
    step x (j-n) = if t=9 then col (n+1) 0 else col n (t+1) := by
  have masked : (col n t || x (j-n+1)) =
      (col n t || (state n).2.testBit t) := by
    cases n with
    | zero =>
      rw [Int.natCast_zero,Int.sub_zero,r]
      have h : ∀ i : Fin 10, ∀ v : Bool,
          (col 0 i.val || (response v).testBit i.val) =
          (col 0 i.val || (state 0).2.testBit i.val) := by decide +kernel
      exact h ⟨t,lt⟩ _
    | succ n =>
      rw [show j-↑(n+1:Nat)+1=j-n by omega,l]
      rfl
  rw [step,show j-↑n-1=j-↑(n+1:Nat) by omega,l,l,inverse _ _ lt,localRule,localRule,masked]
  simp [Bool.xor_assoc]

private theorem Active.advance (v : Active x j b t) (lt : t<10) :
    x (j+1)=(response b).testBit t ∧
    Member (step x) j 17 (scan b (10-t-1)) := by
  have m := v.2
  rw [show 10-t=10-t-1+1 by omega,scan,show 10-(10-t-1+1)=t by omega] at m
  simp only [Member,Nat.testBit_and,Bool.and_eq_true] at m
  obtain ⟨one,tail⟩ := m
  constructor
  · rw [mask] at one
    have low : (word x (j+1) 17).testBit 0=x (j+1) := by
      simpa using word_bit x (j+1) (show 0<17 by decide)
    cases u : (response b).testBit t <;>
      simp only [u,if_false,if_true,Bool.false_eq_true,full_bit,decide_eq_true (short _ _ _),
        zeroes_bit (show 0<17 by decide) (short _ _ _),low,Nat.testBit_xor] at one <;>
      simpa using one
  have e : x j=command.testBit t := by simpa only [Int.natCast_zero,Int.sub_zero] using v.1 0
  rw [←e] at tail
  exact pre_step _ _ _ _ tail


private theorem low_word (x : Row) (i : Int) (m n : Nat) (mn : m≤n) :
    word x i n % (2^m)=word x i m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases lt : k<m
  · rw [decide_eq_true lt,Bool.true_and,word_bit _ _ lt,word_bit _ _ (by omega)]
  rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem Ready.active (h : Ready x j b) : Active x j b 0 := by
  refine ⟨h.1,?_⟩
  let w := repeatBlock (2^16) (zone b) 1
  have k : Member x j 17 (w &&& scan b 10) := by
    rw [(check b).1,Member,repeat_bit,low_word _ _ _ _ (by decide),decide_eq_true
      (show word x (j+1) 17<2^16*2^1 from short _ _ 17),Bool.true_and]
    exact h.2
  rw [Member,Nat.testBit_and,Bool.and_eq_true] at k
  exact k.2

private theorem Ready.during (h : Ready x j b) (ht : t<10) :
    Active (run x t) j b t := by
  induction t with
  | zero => exact h.active
  | succ t ih =>
    have u := ih (by omega)
    obtain ⟨v,w⟩ := u.advance (by omega)
    refine ⟨?_,?_⟩
    · intro n
      rw [run,u.1.step_at v (by omega),if_neg (by omega)]
    rw [show 10-(t+1)=10-t-1 by omega]
    exact w

private theorem ended (h : Member x j 17 (finish b)) :
    x (j+1)=true ∧ Member x (j+1) 16 (zone b) := by
  have e : x (j+1)=true := by
    have k := congrArg (fun a => Nat.testBit a (word x (j+1) 17)) (check b).2.1
    have v : (word x (j+1) 17).testBit 0=x (j+1) := by
      simpa using word_bit x (j+1) (show 0<17 by decide)
    unfold Member at h
    simp only [Nat.testBit_and,h,zeroes_bit (show 0<17 by decide) (short _ _ _),
      v,Nat.zero_testBit,Bool.true_and] at k
    simpa using k
  refine ⟨e,?_⟩
  rw [Member,←(check b).2.2.1,compact_even _ (short _ _ _),Nat.testBit_shiftRight]
  rw [Member,word,e] at h
  exact h

theorem Ready.read (h : Ready x j b) (ht : t<10) :
    run x t (j+1)=(response b).testBit t := ((h.during ht).advance ht).1

theorem Ready.next (h : Ready x j b) : Ready (run x 10) (j+1) b := by
  have u := h.during (show 9<10 by decide)
  obtain ⟨e,s⟩ := u.advance (by decide)
  have r := ended (b:=b) s
  refine ⟨?_,r.2⟩
  intro n
  cases n with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero]
    exact r.1
  | succ n =>
    rw [show j+1-↑(n+1:Nat)=j-n by omega,run,u.1.step_at e (by decide),if_pos rfl]

theorem Ready.travel (h : Ready x j b) (k : Nat) : Ready (run x (10*k)) (j+k) b := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,show j+↑(k+1:Nat)=j+k+1 by omega]
    exact ih.next

theorem Ready.sample (h : Ready x j b) (k : Nat) : run x (10*k+2) (j+k+1)=b := by
  rw [run_add,(h.travel k).read (by decide)]
  cases b <;> rfl

/-- The short invariant at the entrance to each ten-step period. -/
def Window (x : Row) (j : Int) (b : Bool) :=
  if b then word x (j+1) 13=4521
  else let w := word x (j+1) 4
       w=3 ∨ w=5 ∨ w=13

set_option exponentiation.threshold 5000 in
theorem ready : Ready x j b ↔ Left x j 0 ∧ Window x j b := by
  simp only [Ready,Window,Member,zone]
  apply and_congr_right
  intro _
  cases b
  · simp only [if_false, Bool.false_eq_true,repeat_bit,decide_eq_true
      (show word x (j+1) 16<16*2^12 from short _ _ 16),Bool.true_and]
    have l : (word x (j+1) 16)%16=word x (j+1) 4 := low_word _ _ 4 16 (by decide)
    rw [l]
    let u : Fin 16 := ⟨word x (j+1) 4, short _ _ 4⟩
    have e : ∀ i : Fin 16,
        (2^3+2^5+2^13:Nat).testBit i.val=true ↔ i.val=3 ∨ i.val=5 ∨ i.val=13 := by
      decide +kernel
    exact e u
  · simp only [if_true,repeat_bit,decide_eq_true
      (show word x (j+1) 16<8192*2^3 from short _ _ 16),Bool.true_and]
    have l : (word x (j+1) 16)%8192=word x (j+1) 13 := low_word _ _ 13 16 (by decide)
    rw [l,Nat.testBit_two_pow]
    simp [eq_comm]

def payload (b : Bool) (i : Int) := (initialWord b).testBit (i-1).toNat

theorem start (a : Left x j 0)
    (e : ∀ i : Int, 1≤i → i≤13 → x (j+i)=payload b i) : Ready x j b := by
  refine ready.mpr ⟨a,?_⟩
  have m : word x (j+1) 13=initialWord b := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases lt : k<13
    · rw [word_bit _ _ lt,Int.add_assoc,e _ (by omega) (by omega),payload]
      congr 1
      omega
    have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt lt)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) h),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases b <;> decide) h)]
  have p := low_word x (j+1) 4 13 (by decide)
  rw [m] at p
  simp only [Window,m,←p]
  cases b <;> decide

private theorem wrap (n : Nat) (hn : 1≤n) : state n=state (1+(n-1)%101) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<102
    · rw [Nat.mod_eq_of_lt (by omega),Nat.add_sub_of_le hn]
    have v := repeats (n-101) (by omega)
    rw [Nat.sub_add_cancel (by omega : 101≤n)] at v
    rw [v,ih (n-101) (by omega) (by omega),
      show (n-101-1)%101=(n-1)%101 by omega]

def seed (b : Bool) (i : Int) := if i≤0 then col (-i).toNat 0 else payload b i

def encode : Encoding where
  left := ⟨List.ofFn (fun j : Fin 101 => col (1+j.val) 0),by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := List.ofFn (fun i : Fin 14 => seed (w.head?.getD false) i.val)

theorem encoded (w : List Bool) (i : Int) :
    encode.row w i = seed (w.head?.getD false) i := by
  simp only [Encoding.row,encode,List.length_ofFn]
  split
  · rename_i h
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,
      seed,if_pos (by omega : i≤0),col]
    rw [wrap (-i).toNat (by omega)]
    congr 4
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  simp only [seed,if_neg (by omega : ¬i≤0),payload]
  have h := Nat.pow_le_pow_right (by decide : 0<2)
    (show 13≤(i-1).toNat by omega)
  have d : initialWord (w.head?.getD false)<2^13 := by
    cases w.head?.getD false <;> decide
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d h)]
  simp [Period.read]

theorem initialized (w : List Bool) : Ready (encode.row w) 0 (w.head?.getD false) := by
  apply start
  · intro n
    rw [encoded,seed,if_pos (by omega)]
    congr 1
    omega
  intro i lo hi
  rw [encoded,Int.zero_add,seed,if_neg (by omega)]

theorem transmits (w : List Bool) (k : Nat) :
    run (encode.row w) (10*k+2) (k+1)=w.head?.getD false := by
  simpa only [Int.zero_add] using (initialized w).sample k

theorem one_cell (i : Int) (h : i≠3) : seed true i=seed false i := by
  rw [seed,seed]
  split
  · rfl
  by_cases small : i≤13
  · have eq : ∀ k : Fin 13, k.val≠2 →
        (initialWord true).testBit k.val=(initialWord false).testBit k.val := by
      decide +kernel
    exact eq ⟨(i-1).toNat,by omega⟩ (by dsimp;omega)
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤(i-1).toNat by omega)
  rw [payload,payload,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show initialWord true<2^13 by decide) p),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show initialWord false<2^13 by decide) p)]

theorem bit (b : Bool) : seed b 3=(!b) := by cases b <;> decide

/-- The only variable in the initial prefix is the complement at site 3.
The entire right exterior beyond site 13 can vary independently. -/
theorem robust (h : ∀ i : Int, i≤13 → i≠3 → x (j+i)=seed false i) (k : Nat) :
    run x (10*k+2) (j+k+1)=(!x (j+3)) := by
  let b := !x (j+3)
  have a : ∀ i : Int, i≤13 → x (j+i)=seed b i := by
    intro i hi
    by_cases at3 : i=3
    · rw [at3,bit]
      simp [b]
    rw [h i hi at3]
    cases b
    · rfl
    exact (one_cell _ at3).symm
  apply Ready.sample
  apply start
  · intro n
    rw [Int.sub_eq_add_neg,a _ (by omega),seed,if_pos (by omega)]
    congr 1
    omega
  intro i lo hi
  rw [a _ hi,seed,if_neg (by omega)]

end Rule30.RightMemory
