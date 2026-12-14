import Rule30.QuickLifetimeSampleLoop

/-!
Only sites 7, 12 and 31 encode the independent input bits. The right
suffix from 114 onward is arbitrary. The controller reads both
later operands from site 10 on the running row.
-/
namespace Rule30.Quick.Seven.Sampler
open Lifetime (InBox change storeBit)

def pattern (p q r : Bool) : Nat :=
  0xf3b42f1a8 ||| (p.toNat <<< 6) ||| (q.toNat <<< 11) ||| (r.toNat <<< 30)
def payload (p q r : Bool) (u : Nat) := pattern p q r ||| (u <<< 113)
def seed (p q r : Bool) (u : Nat) := frame 24 (payload p q r u)
def commit (x : Nat) (w : Bool) := storeBit (word (resume x) 24) w

theorem low (p q r : Bool) (u : Nat) : Agree (payload p q r u) (pattern p q r) 113 := by
  intro i l
  rw [payload,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬113≤i)]
  simp

private theorem small : ∀ p q r : Bool, pattern p q r<2^36 := by decide

theorem suffix (p q r : Bool) (u j : Nat) : seed p q r u (114+↑j)=u.testBit j := by
  rw [seed,frame,show (114:Int)+↑j=1+↑(113+j:Nat) by omega,Decade.east,
    payload,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (small p q r)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 36≤113+j)))]
  simp [show 113+j-113=j by omega]

theorem raw (p q r : Bool) (u : Nat) (i : Int) :
    seed p q r u i=if i=7 then p else if i=12 then q else if i=31 then r
      else seed false false false u i := by
  by_cases e : i≤0
  · simp [seed,frame,Decade.packed,e,show i≠7 by omega,show i≠12 by omega,show i≠31 by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  by_cases h : j<36
  · have b := (show ∀ p q r : Bool, ∀ k : Fin 36,
      (pattern p q r).testBit k.val=if (1:Int)+↑k.val=7 then p
        else if (1:Int)+↑k.val=12 then q else if (1:Int)+↑k.val=31 then r
        else (pattern false false false).testBit k.val by decide +kernel) p q r ⟨j,h⟩
    rw [seed,seed,frame,frame,Decade.east,Decade.east,low _ _ _ _ j (by omega),
      low false false false _ j (by omega)]
    exact b
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),seed,seed,frame,frame,
    Decade.east,Decade.east,payload,payload,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small p q r)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small false false false)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h)))]

abbrev PairWorks (p q r : Bool) (x : Nat) :=
  Lifetime.Witness (rear p 0) x (if q then 66 else 63) 0 ∧
  operand (resume x)=q ∧ ∀ b : Bool, operand (resume (commit x b))=r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem selected : ∀ p q r : Bool, PairWorks p q r (pattern p q r) := by
  decide +kernel

variable (p q r : Bool) (u : Nat)

theorem pair :
    let x := payload p q r u
    InBox x (rear p 0) ∧ operand (resume x)=q ∧
    ∀ b : Bool, operand (resume (commit x b))=r := by
  have h := low p q r u
  have s := selected p q r
  have g : Agree (resume (payload p q r u)) (resume (pattern p q r)) 83 :=
    Decade.agree rest h
  have eq : (payload p q r u)%65536=(pattern p q r)%65536 :=
    Twenty.equal_mod (n:=16) (fun i l => h i (by omega))
  have active {x y : Nat} (e : Agree x y 83) : operand x=operand y := by
    have d : Agree (word x 19) (word y 19) 10 :=
      Decade.agree schedule (fun _ l => e _ (by omega))
    exact d 9 (by decide)
  refine ⟨⟨⟨_,s.1.1⟩,eq.trans s.1.2⟩,(active g).trans s.2.1,?_⟩
  intro b
  have z : Agree (word (resume (payload p q r u)) 24) (word (resume (pattern p q r)) 24) 59 :=
    Decade.agree schedule g
  have a : Agree (commit (payload p q r u) b) (commit (pattern p q r) b) 59 := by
    intro j l
    rw [commit,commit,Lifetime.stored_bit,Lifetime.stored_bit,z j l]
  have y : Agree (resume (commit (payload p q r u) b)) (resume (commit (pattern p q r) b)) 29 :=
    Decade.agree rest a
  exact (Decade.agree (n:=10) (t:=19) schedule y 9 (by decide)).trans (s.2.2 b)

theorem inputs :
    let z := seed p q r u
    Ready p (run z 30) ∧ run z 49 10=q ∧
    ∀ b, run (change (run z 54) b) 49 10=r := by
  obtain ⟨a,c,d⟩ := pair p q r u
  obtain ⟨g,h⟩ := restored a
  have m : Ready p (run (seed p q r u) 30) := ⟨_,g,h⟩
  refine ⟨m,?_,?_⟩
  · dsimp only
    rw [show 49=30+19 by decide,run_add,seed,h]
    exact (word_gate g).1.trans c
  intro b
  let y := word (resume (payload p q r u)) 24
  obtain ⟨s,t⟩ := checked g 24 (by decide)
  have z : change (frame 24 y) b=frame 24 (storeBit y b) := by
    funext j
    by_cases neg : j≤0
    · rw [change,if_neg (by omega),frame,frame,Decade.packed,Decade.packed,if_pos neg,if_pos neg]
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
    rw [change,frame,frame,Decade.east,Decade.east,Lifetime.stored_bit]
    split <;> split <;> first |rfl|omega
  obtain ⟨j,e⟩ := restored (merge s b)
  rw [show 54=30+24 by decide,run_add _ 30 24,seed,h,t,z,show 49=30+19 by decide,
    run_add _ 30 19,e]
  exact (word_gate j).1.trans (d b)

end Rule30.Quick.Seven.Sampler
