import Rule30.CouplerStripe

/-! The first disagreement with an alternating west can retreat
four cells per tick. Two ten-bit prefixes suffice for a closed
inverse certificate. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def Form (v : Nat) := v=0xf1 ∨ v=0x171
def First (x z : Row) (a : Int) := (∀i<a,x i=z i) ∧ x a≠z a
def Gate (x z : Row) (a : Int) :=
  Alt z ∧ z a=false ∧ (∀i<a,x i=z i) ∧ Form (word x a 10)

open Rotor.Front.Pair.Compass.Queue.Flare.Port (shrink)
open Packet (Has)
open Plan.Packed (update)

theorem Gate.first (h : Gate x z a) : First x z a := by
  refine ⟨h.2.2.1,?_⟩
  have d := word_bit x a (show 0<10 by decide)
  rw [Int.natCast_zero,Int.add_zero] at d
  rw [←d,h.2.1]
  rcases h.2.2.2 with e|e <;> rw [e] <;> decide

theorem packed (x : Row) (i : Int) (n : Nat) :
    word (step x) (i+1) n=update 1 (word x i (n+2))%2^n := by
  have p : Has x i (n+2) (word x i (n+2)) := fun _ l => word_bit _ _ l
  have q := p.after (m:=n) 1 (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases g : j<n
  · rw [decide_eq_true g,Bool.true_and,word_bit _ _ g]
    exact (q j g).symm
  rw [decide_eq_false g,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem backMatch (u : Match (step x) (step y) (a+1) m)
    (h : x (a+↑m)=y (a+↑m)) (v : x (a+↑m+1)=y (a+↑m+1)) :
    Match x y a (m+2) := by
  induction m generalizing a with
  | zero =>
    intro i l g
    rcases (show i=a ∨ i=a+1 by omega) with rfl|rfl
    · simpa using h
    simpa using v
  | succ m ih =>
    rw [show a+↑(m+1:Nat)=a+1+↑m by omega] at h v
    have r := ih (a:=a+1) (fun i e l => u i (by omega) (by omega)) h v
    intro i l g
    by_cases e : a<i
    · exact r _ e (by omega)
    rw [show i=a by omega]
    have c := u (a+1) (by omega) (by omega)
    rw [step,step,Int.add_sub_cancel,r (a+1) (by omega) (by omega),
      r (a+1+1) (by omega) (by omega)] at c
    simpa [localRule] using c

def seed (p q r : Bool) :=
  if p then (if q then (if r then 0x74f1 else 0x34f1) else
    (if r then 0x54f1 else 0x0cf1)) else
    (if q then (if r then 0x7971 else 0x3971) else (if r then 0x5971 else 0x04f1))

def raw (a : Int) (v : Nat) : Row := fun i => v.testBit (i-a).toNat

theorem rawWord (a : Int) (v n : Nat) : word (raw a v) a n=v%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases e : i<n
  · rw [word_bit _ _ e,decide_eq_true e,Bool.true_and,raw,
      show (a+↑i-a).toNat=i by omega]
  rw [decide_eq_false e,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem verify (p : Bool) (u : word (step x) (a+1) 13=5+8*(if p then 0x171 else 0xf1)) :
    Form (word x a 10) := by
  let q := x (a+13)
  let r := x (a+14)
  let w := seed p q r
  have z : update 1 (w%2^15)%2^13=5+8*(if p then 0x171 else 0xf1) ∧
      w.testBit 13=q ∧ w.testBit 14=r ∧ (w%1024=0xf1 ∨ w%1024=0x171) := by
    have t : ∀p q r : Bool,let v := seed p q r
      update 1 (v%2^15)%2^13=5+8*(if p then 0x171 else 0xf1) ∧
      v.testBit 13=q ∧ v.testBit 14=r ∧ (v%1024=0xf1 ∨ v%1024=0x171) :=
      by decide +kernel
    exact t p q r
  have d : word (step x) (a+1) 13=word (step (raw a w)) (a+1) 13 := by
    rw [packed (raw a w),rawWord,u]
    exact z.1.symm
  have g : Match (step x) (step (raw a w)) (a+1) 13 := by
    intro i l c
    have e := congrArg (fun k => k.testBit (i-(a+1)).toNat) d
    dsimp only at e
    rw [word_bit _ _ (by omega),word_bit _ _ (by omega),
      show a+1+↑(i-(a+1)).toNat=i by omega] at e
    exact e
  have f := backMatch g (by rw [raw,show (a+↑(13:Nat)-a).toNat=13 by omega];exact z.2.1.symm)
    (by rw [raw,show (a+↑(13:Nat)+1-a).toNat=14 by omega,show a+↑(13:Nat)+1=a+14 by omega]
        exact z.2.2.1.symm)
  have e : word x a 10=word (raw a w) a 10 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases l : j<10
    · rw [word_bit _ _ l,word_bit _ _ l,f _ (by omega) (by omega)]
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤j)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) b),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) b)]
  rw [e,rawWord]
  exact z.2.2.2

theorem Gate.prev (h : Gate (step x) z a) : Gate x z (a-4) := by
  obtain ⟨b,e,c,u⟩ := h
  have p : z (a-4)=false := by
    rw [←b.four (a-4),Int.sub_add_cancel,e]
  have q : z (a-3)=true := by rw [show a-3=a-4+1 by omega,b _,p];rfl
  have r : z (a-2)=false := by rw [show a-2=a-4+2 by omega,b.two,p]
  have s : z (a-1)=true := by rw [b.left,e];rfl
  refine ⟨b,p,?_,?_⟩
  · intro i l
    exact recover b (fun j _ k => c j (by omega))
  rcases u with d|d
  · apply verify false
    rw [show a-4+1=a-3 by omega,word,c _ (by omega),q,show a-3+1=a-2 by omega,
      word,c _ (by omega),r,show a-2+1=a-1 by omega,word,c _ (by omega),s,
      Int.sub_add_cancel,d]
    rfl
  apply verify true
  rw [show a-4+1=a-3 by omega,word,c _ (by omega),q,show a-3+1=a-2 by omega,
    word,c _ (by omega),r,show a-2+1=a-1 by omega,word,c _ (by omega),s,
    Int.sub_add_cancel,d]
  rfl

theorem rewind (h : Gate (run x t) z a) : Gate x z (a-4*↑t) := by
  induction t generalizing a with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [show a-4*↑(t+1:Nat)=a-4-4*↑t by omega]
    exact ih (Gate.prev h)

end Rule30.Coupler.Stripe
