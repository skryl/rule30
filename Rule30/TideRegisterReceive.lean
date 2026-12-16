import Rule30.TideRegisterData
import Rule30.TideRegisterPacket

/-! Receive a fixed seven-cell spatial pattern on a running row.
Only the first 34 cells matter. The eastern tail may be infinite. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
variable {p : Plan}
open Rule30.TideKernel.Watch (goal receipt beginFront nextFront lowerEq sameFront)

def port (x : Row) := wrd x 33 7

def message := 84

theorem window (x : Row) :
    wrd (Rule30.step x) 6 34=
      Rule30.TideKernel.cycleBit (wrd x 6 35) (x 5).toNat%2^34 := by
  let v := wrd x 6 35
  have h (i : Nat) (l : i<35) : x (6+↑i)=v.testBit i := (Center.word_bit _ _ l).symm
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<34
  · rw [Center.word_bit _ _ l,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    change Rule30.step x (6+↑i)=
      (((v <<< 1) ||| (x 5).toNat) ^^^ (v ||| (v >>> 1))).testBit i
    rw [Rule30.step,localRule,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_shiftRight,
      h i (by omega),show 6+↑i+1=(6:Int)+↑(1+i:Nat) by omega,h _ (by omega)]
    cases i with
    | zero =>
      rw [show (6:Int)+↑(0:Nat)-1=5 by decide]
      cases x 5 <;> rfl
    | succ i =>
      rw [show (6:Int)+↑(i+1:Nat)-1=6+↑i by omega,h i (by omega)]
      have z : (x 5).toNat<2^(i+1) := by
        have : 2^1≤2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
        cases x 5 <;> simp <;> omega
      rw [Nat.testBit_lt_two_pow z,Bool.or_false,decide_eq_true (by omega : i+1≥1)]
      simp
  have m := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) m),
      Nat.testBit_mod_two_pow,decide_eq_false l,Bool.false_and]

theorem table (h : Pool x) (f : wrd x 6 34=0x2a24e6dc8) (l : n≤101) :
    Rule30.TideKernel.Watch.known n (wrd (run x n) 6 35) := by
  induction n with
  | zero => exact beginFront ((Center.Reverse.crop _ _ _).trans f)
  | succ n ih =>
    have q := nextFront (t:=11) (by omega : n<101) (ih (by omega)) (by decide)
    apply sameFront (l:=l) _ q
    have v : ∀r : Fin 11,((Tidepool.low r.val).testBit 5).toNat=
        (if r.val=0 ∨ r.val=9 then 0 else 1) := by decide
    have d : (Tidepool.drive n).toNat=Rule30.TideKernel.Cursor.drive n := v ⟨n%11,by omega⟩
    rw [Center.Reverse.crop,run,window,neighborhood h,d]
    unfold Rule30.TideKernel.Watch.tick Rule30.TideKernel.Cursor.drive
    rw [show (11+n)%11=n%11 by omega]

theorem receive (h : Pool x) (f : wrd x 6 34=0x2a24e6dc8) (l : n≤101) :
    run x n 6=goal n := by
  have a := receipt l (table h f l)
  rw [Center.word_bit _ _ (by decide : 0<35)] at a
  exact a

theorem localFrame (h : Safe p) (l : 374≤t) (e : t%22=11)
    (g : ∀i : Int,i<33 → x i=tape p t i) (q : port x=message) :
    Pool x ∧ wrd x 6 34=0x2a24e6dc8 := by
  have k : Pool (tape p t) := (safe true p h.outside t).poolAt 0 (by omega)
  constructor
  · constructor
    · intro i f;rw [g i (by omega),k.1 i f]
    rw [←k.2]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases f : i<8
    · rw [Center.word_bit _ _ f,Center.word_bit _ _ f,g _ (by omega)]
    have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt f)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d)]
  have a := lowWide (ready h l)
  rw [e] at a
  have r : ∀i : Fin 27,(Rule30.TideKernel.Watch.low 11).testBit i.val=
      (0x2a24e6dc8:Nat).testBit i.val := by decide +kernel
  have s : ∀i : Fin 7,message.testBit i.val=
      (0x2a24e6dc8:Nat).testBit (27+i.val) := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases f : i<34
  · rw [Center.word_bit _ _ f]
    by_cases b : i<27
    · rw [g _ (by omega),packedAt h _ i]
      have v := r ⟨i,b⟩
      change (Rule30.TideKernel.Watch.low 11).testBit i=(0x2a24e6dc8:Nat).testBit i at v
      rw [←a,Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and] at v
      exact v
    have m : i-27<7 := by omega
    have v : message.testBit (i-27)=(0x2a24e6dc8:Nat).testBit (27+(i-27)) :=
      s ⟨i-27,m⟩
    rw [←q,port,Center.word_bit _ _ m,show 27+(i-27)=i by omega,
      show 33+↑(i-27:Nat)=(6:Int)+↑i by omega] at v
    exact v
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt f)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2a24e6dc8<2^34) d)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register
