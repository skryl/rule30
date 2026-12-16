import Rule30.CompassQueueFlareResendRiseCheck

/-! The low boundary supplied by the waiting invariant licenses every step of the backward certificate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise

open Center (word_bit)
open Center.Reverse (word short)
open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
set_option Elab.async false
variable {x : Row} {a : Int} {j k n t u : Nat}

def Stage (x : Row) (a : Int) (t : Nat) :=
  Band x (a+5) (52+39*↑(t%11)) 11 (Port.hold (t%11))

def ok (x : Row) (a : Int) (d : Nat) := d.testBit (word x (a+7) 19)=true

def narrow : Nat → Nat
  | 0 => 0x8008000880080008
  | 1 => 0x1010001010000011
  | 2 => 0x4000404100404041
  | 3 => 0x406040400040406
  | 4 => 0x4440044044000444
  | 5 => 0x400044404040444
  | 6 => 0x8880088008000880
  | 7 => 0x200020002020202
  | 8 => 0x4400400444004004
  | 9 => 0x44000400040444
  | 10 => 0x4440044044040440
  | _ => 0

private theorem subset : ∀ i : Fin 11,
    Port.hold i.val &&& repeatBlock 64 (narrow i.val) 5=Port.hold i.val := by decide +kernel

private theorem projected (i : Fin 11) (d : Nat) (h : (Port.hold i.val).testBit d=true) :
    (narrow i.val).testBit (d%64)=true := by
  have z := congrArg (fun k : Nat => k.testBit d) (subset i)
  dsimp only at z
  rw [Nat.testBit_and,h,Bool.true_and,repeat_bit,Bool.and_eq_true] at z
  exact z.2

private theorem edgeCheck (i : Fin 11) (d : Nat) (h : (Port.hold i.val).testBit d=true) :
    (guardAt i.val (d.testBit 1)).testBit (d/4%16)=true := by
  have v : ∀ i : Fin 11, ∀ d : Fin 64, (narrow i.val).testBit d.val=true →
      (guardAt i.val (d.val.testBit 1)).testBit (d.val/4%16)=true := by decide +kernel
  have z := v i ⟨d%64,by omega⟩ (projected i d h)
  dsimp only at z
  rw [show d%64/4%16=d/4%16 by omega,show 64=2^6 by decide,
    Nat.testBit_mod_two_pow,decide_eq_true (by decide),Bool.true_and] at z
  exact z

theorem pureCheck (i : Nat) (h : (Port.hold 7).testBit i=true) :
    i%4=1 := by
  have q : ∀ i : Fin 64,(narrow 7).testBit i.val=true → i.val%4=1 := by decide +kernel
  have e := q ⟨i%64,by omega⟩ (projected ⟨7,by decide⟩ i h)
  dsimp only at e
  omega

theorem pureStop (i : Nat) (h : (Port.hold 9).testBit i=true) :
    i%4=2 := by
  have q : ∀ i : Fin 64,(narrow 9).testBit i.val=true → i.val%4=2 := by decide +kernel
  have e := q ⟨i%64,by omega⟩ (projected ⟨9,by decide⟩ i h)
  dsimp only at e
  omega

theorem stage (h : Rest x a) (p : ∀ i<t/11,¬doubleLow x a i) :
    Stage (run x t) a t := by
  have q := (Port.resting h (h.quiet.mpr p)).mid (t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at q
  exact q

theorem goodEdge (h : Stage x a t) :
    (guardAt t (x (a+6))).testBit (word x (a+7) 19%16)=true := by
  have g := edgeCheck ⟨t%11,by omega⟩ (word x (a+5) 11) h.2
  have m : guardAt (t%11)=guardAt t := by
    have r : edge (t%11)=edge t := same (by omega)
    funext b
    rw [guardAt,guardAt,Nat.mod_mod,r]
  dsimp only at g
  rw [m,word_bit _ _ (by decide),show a+5+↑(1:Nat)=a+6 by omega,
    show word x (a+5) 11/4=word x (a+5) 11/2/2 by omega,
    Center.Reverse.tail,Center.Reverse.tail,show a+5+1+1=a+7 by omega] at g
  rw [show 16=2^4 by decide,Port.shrink _ _ _ 4 (by decide)] at g ⊢
  exact g

theorem legal {d : Nat} (h : Stage x a t)
    (u : ok x a (enter t false d &&& enter t true d)) :
    ok (Rule30.step x) a d := by
  have g := goodEdge h
  have z : guardAt t (x (a+6)) ≠ 0 := by intro q;rw [q,Nat.zero_testBit] at g;contradiction
  rw [ok,Nat.testBit_and,Bool.and_eq_true] at u
  have q : ok x a (enter t (x (a+6)) d) := by cases x (a+6);exact u.1;exact u.2
  have v := short x (a+7) 19
  rw [ok,enter,if_neg z,Nat.testBit_or,Nat.testBit_xor,full_bit,decide_eq_true v,
    repeat_bit,show 16*2^15=2^19 by decide,decide_eq_true v,g] at q
  have f := pre_step x (a+6) 19 d (by rw [show a+6+1=a+7 by omega];exact q)
  rw [show a+6+1=a+7 by omega] at f
  exact f

theorem initial (h : Rest x a) : ok x a (test 75) := by
  have z : word x (a+7) 19%4=0 := by
    rw [show 4=2^2 by decide,Port.shrink _ _ _ 2 (by decide)]
    have v := h.2
    have y : word x a 9/2/2/2/2/2/2/2=0 := by rw [v]
    simp only [Center.Reverse.tail] at y
    rw [show a+1+1+1+1+1+1+1=a+7 by omega] at y
    exact y
  have v := short x (a+7) 19
  have p := congrArg (fun y : Nat => y.testBit (word x (a+7) 19)) certified
  dsimp only at p
  rw [Nat.testBit_and,start,repeat_bit,show 4*2^17=2^19 by decide,decide_eq_true v,z,show (1:Nat).testBit 0=true by decide,Bool.true_and,Bool.true_and] at p
  exact p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise
