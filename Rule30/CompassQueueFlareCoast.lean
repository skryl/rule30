import Rule30.CompassQueueFlareRounds

/-! Two consecutive rays following a periodic plate constrain the
next ray. All positions here use coordinates moving east at speed 1. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
open Center (word_bit)
open Center.Reverse (word short crop)
open Watched.Control.Motion.Vault.Ray (hop hop_bit)
open Ruler (frame)

structure Plate where
  read : Int → Bool
  period : Nat
  east : Int
  drift : Int
  phase : Int → Nat
  past : Nat → Nat
  future : Nat → Nat
  inRange : ∀ a,phase a<period
  left : ∀ a,read (↑(phase a)-east)=read (a-east)
  centre : ∀ a,read (phase a)=read a
  right : ∀ a,read (↑(phase a)+east)=read (a+east)
  back : ∀ a,phase (a-drift)=past (phase a)
  advance : ∀ a,phase (a+drift)=future (phase a)
  rule : ∀ a,localRule (read (a-east)) (read a) (read (a+east))=read (a+drift-east)

def Line (M : Plate) (x : Row) (r p : Int) (A B : Nat) :=
  ∀ t, A≤t → t≤B →
    frame x t (r-2)=M.read (p+M.drift*↑t-2*M.east) ∧
    frame x t (r-1)=M.read (p+M.drift*↑t-M.east)

def possible (M : Plate) (i z : Nat) :=
  (M.read (↑i-M.east) || z.testBit 0==M.read i) &&
    (z.testBit 0 || z.testBit 1)==(M.read i || M.read (↑i+M.east))

def Bad (M : Plate) (i w u v z : Nat) :=
  ∀ (x : Row) (r p : Int) (A B t : Nat), Line M x r p A B →
    A+u≤t → t+v≤B → M.phase (p+M.drift*↑t)=i →
    word (frame x t) r w≠z

theorem update (x : Row) (t : Nat) (r : Int) :
    frame x (t+1) r=localRule (frame x t r) (frame x t (r+1)) (frame x t (r+2)) := by
  rw [frame,run,Rule30.step,frame,frame,frame]
  congr 2 <;> omega

theorem guard {M : Plate} {i z : Nat} (h : possible M i z=false) : Bad M i 2 0 1 z := by
  intro x r p A B t a d e g w
  have b := a t (by omega) (by omega)
  have c := a (t+1) (by omega) e
  have h₁ := update x t (r-2)
  have h₂ := update x t (r-1)
  rw [b.1,c.1,show r-2+1=r-1 by omega,b.2,show r-2+2=r by omega] at h₁
  rw [b.2,c.2,Int.sub_add_cancel,show r-1+2=r+1 by omega] at h₂
  have l := M.rule (p+M.drift*↑t-M.east)
  have k := M.rule (p+M.drift*↑t)
  have tz : p+M.drift*↑(t+1)=p+M.drift*↑t+M.drift := by
    rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one];omega
  rw [tz,show p+M.drift*↑t+M.drift-2*M.east=p+M.drift*↑t-M.east+M.drift-M.east by omega,
    ←l,show p+M.drift*↑t-M.east-M.east=p+M.drift*↑t-2*M.east by omega,Int.sub_add_cancel] at h₁
  rw [tz,←k] at h₂
  rw [possible,←w,word_bit _ _ (by decide),word_bit _ _ (by decide),
    Int.natCast_zero,Int.add_zero,Int.natCast_one,←g,M.left,M.centre,M.right] at h
  have m : ∀ a b c d e f : Bool,
      localRule a b c=localRule a b e →
      localRule b c d=localRule b e f →
      ((b || e==c) && (e || f)==(c || d))=true := by decide
  rw [m _ _ _ _ _ _ h₁ h₂] at h
  contradiction

theorem trimmed (x : Row) (r : Int) {u w : Nat} (h : u≤w) :
    word x r w%2^u=word x r u := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases e : j<u
  · rw [decide_eq_true e,Bool.true_and,word_bit _ _ e,word_bit _ _ (by omega)]
  rw [decide_eq_false e,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem forward (x : Row) (t : Nat) (r : Int) (w : Nat) :
    word (frame x (t+1)) r w=hop (word (frame x t) r (w+2))%2^w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases l : j<w
  · rw [decide_eq_true l,Bool.true_and,word_bit _ _ l,update,hop_bit,
      word_bit _ _ (by omega),word_bit _ _ (by omega),word_bit _ _ (by omega)]
    congr 2 <;> omega
  rw [decide_eq_false l,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem inject {x y w : Nat} (h : x>>>w=y>>>w) (f : hop x%2^w=hop y%2^w) : x=y := by
  have e (n : Nat) : ∀ k, w≤k+n → x.testBit k=y.testBit k := by
    induction n with
    | zero =>
      intro k a
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show w≤k by omega)
      rw [←Nat.testBit_shiftRight,h,Nat.testBit_shiftRight]
    | succ n ih =>
      intro k a
      by_cases l : k<w
      · have p := congrArg (fun z : Nat => z.testBit k) f
        dsimp only at p
        rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true l,
          Bool.true_and,Bool.true_and,hop_bit,hop_bit,ih (k+1) (by omega),
          ih (k+2) (by omega)] at p
        exact (show ∀ a b c d : Bool,localRule a c d=localRule b c d → a=b by decide) _ _ _ _ p
      exact ih _ (by omega)
  exact Nat.eq_of_testBit_eq fun i => e w i (by omega)

theorem extension (x : Row) (r : Int) (w d : Nat) :
    ∃ b : Fin (2^d),word x r (w+d)=word x r w+2^w*b.val := by
  let y := word x r (w+d)
  have h : y/2^w<2^d := by
    rw [Nat.div_lt_iff_lt_mul (by exact Nat.two_pow_pos _),Nat.mul_comm,←Nat.pow_add]
    exact short ..
  refine ⟨⟨_,h⟩,?_⟩
  rw [←trimmed x r (show w≤w+d by omega)]
  exact (Nat.mod_add_div y _).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
