import Rule30.QuickMixerWatch

/-!
The first three bits are literal cells. The second and third are
sampled 108 ticks apart. Even changing the first answer at site 7
preserves the later sample.
-/
namespace Rule30.Quick.Seven.Mixer
open Lifetime (InBox storeBit)

def pattern (a b c : Bool) : Nat :=
  0xfc49aa8 ||| (a.toNat <<< 6) ||| (b.toNat <<< 10) ||| (c.toNat <<< 43)
def payload (a b c : Bool) (x : Nat) := pattern a b c ||| (x <<< 167)
def seed (r : Decade.Rail) (a b c : Bool) (x : Nat) := setUp r (payload a b c x)

private theorem small : ∀ a b c : Bool, pattern a b c<2^44 := by decide

theorem low (a b c : Bool) (x : Nat) : Agree (payload a b c x) (pattern a b c) 167 := by
  intro i l
  rw [payload,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬167≤i)]
  simp

theorem suffix (r : Decade.Rail) (a b c : Bool) (x j : Nat) :
    seed r a b c x (168+↑j)=x.testBit j := by
  rw [seed,setUp,show (168:Int)+↑j=1+↑(167+j:Nat) by omega,Decade.east,
    payload,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (small a b c)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 44≤167+j)))]
  simp [show 167+j-167=j by omega]

theorem raw (r : Decade.Rail) (a b c : Bool) (x : Nat) (i : Int) :
    seed r a b c x i=if i=7 then a else if i=11 then b else if i=44 then c
      else seed r false false false x i := by
  by_cases e : i≤0
  · simp [seed,setUp,Decade.packed,e,show i≠7 by omega,show i≠11 by omega,show i≠44 by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  by_cases h : j<44
  · have d := (show ∀ a b c : Bool, ∀ k : Fin 44,
      (pattern a b c).testBit k.val=if (1:Int)+↑k.val=7 then a
      else if (1:Int)+↑k.val=11 then b else if (1:Int)+↑k.val=44 then c
      else (pattern false false false).testBit k.val by decide +kernel) a b c ⟨j,h⟩
    rw [seed,setUp,Decade.east,low _ _ _ _ _ (by omega),seed,setUp,Decade.east,
      low _ _ _ _ _ (by omega)]
    exact d
  simp only [if_neg (show (1:Int)+↑j≠7 by omega),if_neg (show (1:Int)+↑j≠11 by omega),
    if_neg (show (1:Int)+↑j≠44 by omega),seed,setUp,Decade.east,payload,Nat.testBit_or,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small a b c)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small false false false)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h)))]

def later (x : Nat) (v : Bool) := Sampler.operand (carry .emit (Sampler.resume (Sampler.commit x v)))

abbrev Check (a b c : Bool) (x : Nat) :=
  Lifetime.Witness (Sampler.rear a 0) x (if b then 40 else 39) 0 ∧
  Sampler.operand (Sampler.resume x)=b ∧ ∀ v : Bool, later x v=c

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem selected : ∀ a b c : Bool, Check a b c (pattern a b c) := by
  decide +kernel

theorem loaded (a b c : Bool) (x : Nat) :
    let y := payload a b c x
    InBox y (Sampler.rear a 0) ∧ Sampler.operand (Sampler.resume y)=b ∧ ∀ v : Bool, later y v=c := by
  have h := low a b c x
  have s := selected a b c
  have g : Agree (Sampler.resume (payload a b c x)) (Sampler.resume (pattern a b c)) 137 :=
    Decade.agree Sampler.rest h
  have eq := Twenty.equal_mod (n:=16) (fun i l => h i (by omega))
  have active {x y : Nat} (e : Agree x y 137) : Sampler.operand x=Sampler.operand y := by
    have d : Agree (Sampler.word x 19) (Sampler.word y 19) 10 :=
      Decade.agree Sampler.schedule (fun _ l => e _ (by omega))
    exact d 9 (by decide)
  refine ⟨⟨⟨_,s.1.1⟩,eq.trans s.1.2⟩,(active g).trans s.2.1,?_⟩
  intro v
  have z : Agree (Sampler.word (Sampler.resume (payload a b c x)) 24)
      (Sampler.word (Sampler.resume (pattern a b c)) 24) 113 := Decade.agree Sampler.schedule g
  have j : Agree (Sampler.commit (payload a b c x) v) (Sampler.commit (pattern a b c) v) 113 := by
    intro i l
    rw [Sampler.commit,Sampler.commit,Lifetime.stored_bit,Lifetime.stored_bit,z i l]
  have m : Agree (Sampler.resume (Sampler.commit (payload a b c x) v)) (Sampler.resume (Sampler.commit (pattern a b c) v)) 83 :=
    Decade.agree Sampler.rest j
  have n : Agree (carry .emit (Sampler.resume (Sampler.commit (payload a b c x) v)))
      (carry .emit (Sampler.resume (Sampler.commit (pattern a b c) v))) 29 := Decade.agree Op.emit.schedule m
  exact (Decade.agree (n:=10) (t:=19) Sampler.schedule n 9 (by decide)).trans (s.2.2 v)

end Rule30.Quick.Seven.Mixer
