import Rule30.BobbinRelayRailTwentyThreeStrikeChoose

/-! Coding and extracting the physical instruction. The seven bits are the constant toggle, a two-entry table and a four-entry table indexed by the current operands. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {p : Bool} {q : Bool → Bool} {r : Bool → Bool → Bool}

theorem fields (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool) :
    let m := encode p q r
    m<128 ∧ m.testBit 0=p ∧ (∀x : Bool,m.testBit (1+x.toNat)=q x) ∧
      ∀x y : Bool,m.testBit (3+2*x.toNat+y.toNat)=r x y := by
  have code (a b c d e f g : Bool) :
      let m := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+
        32*f.toNat+64*g.toNat
      m<128 ∧ m.testBit 0=a ∧ m.testBit 1=b ∧ m.testBit 2=c ∧
        m.testBit 3=d ∧ m.testBit 4=e ∧ m.testBit 5=f ∧ m.testBit 6=g := by
    revert a b c d e f g;decide +kernel
  obtain ⟨l,a,b,c,d,e,f,g⟩ := code p (q false) (q true) (r false false)
    (r false true) (r true false) (r true true)
  refine ⟨l,a,?_,?_⟩
  · intro x;cases x
    · exact b
    exact c
  intro x y
  cases x <;> cases y
  · exact d
  · exact e
  · exact f
  exact g

theorem inject {p' : Bool} {q' : Bool → Bool} {r' : Bool → Bool → Bool}
    (h : encode p q r=encode p' q' r') : p=p' ∧ q=q' ∧ r=r' := by
  have u := fields p q r
  have v := fields p' q' r'
  rw [h] at u
  exact ⟨u.2.1.symm.trans v.2.1,funext (fun x => (u.2.2.1 x).symm.trans (v.2.2.1 x)),
    funext (fun x => funext (fun y => (u.2.2.2 x y).symm.trans (v.2.2.2 x y)))⟩

def applies (t : Nat) (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool) :=
  ∀a : Data,
    let s := pins 0 t a
    pins 0 (t+1) a 0=(s 0 ^^ p) ∧ pins 0 (t+1) a 1=(s 1 ^^ q (s 0)) ∧
    pins 0 (t+1) a 2=(s 2 ^^ r (s 0) (s 1))

theorem performs {t : Nat} (e : action (table t)=encode p q r) : applies t p q r := by
  unfold action at e
  obtain ⟨a,b,c⟩ := inject e
  rw [←a,←b,←c]
  intro d
  dsimp only
  rw [stepPins,stepPins,stepPins,firstControl,secondControl,thirdControl]
  exact ⟨rfl,rfl,rfl⟩

theorem proceed (t : Nat) : advance (t%2==1) (table t)=table (t+1) := by
  simp only [table,advance,packet]

theorem recorded (t n m : Nat) (e : (record n (t%2==1) (table t)).testBit m=true) :
    ∃v,t≤v ∧ v<t+n ∧ action (table v)=m := by
  induction n generalizing t with
  | zero => simp [record] at e
  | succ n ih =>
    rw [record,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,proceed] at e
    rcases e with ⟨p,u⟩|e
    · exact ⟨t,by omega,by omega,by omega⟩
    have h : (!(t%2==1))=((t+1)%2==1) := by
      rcases show t%2=0 ∨ t%2=1 by omega with h|h
      · rw [h,show (t+1)%2=1 by omega];rfl
      rw [h,show (t+1)%2=0 by omega];rfl
    rw [h] at e
    obtain ⟨v,l,u,z⟩ := ih (t+1) e
    exact ⟨v,by omega,by omega,z⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
