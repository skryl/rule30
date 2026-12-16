import Rule30.MovingReelThreadPairAffine

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! A 39-tick block with a freely chosen western continuation.
The active word starts at −1. After the block it starts at −19. -/
open Pulse (prev)

inductive Op where
  | send | hold | skip
  deriving Repr, DecidableEq

def west : Op → Nat
  | .send => ThreadPair.west
  | .hold => 0x766cf5fe77
  | .skip => 0x767ce777f7

def east : Op → Nat
  | .send => ThreadPair.east
  | .hold => 0x182000180
  | .skip => 0x102100008

def head : Op → Nat
  | .send => ThreadPair.head
  | .hold => 0x3da65
  | .skip => 0x2678

def pair (c : Op) (p : Row) : Nat → Nat × Nat
  | 0 => (west c,east c)
  | i+1 =>
    let v := pair c p i
    (prev 39 (p (site i+18)) v.1 v.2,v.1)

def field (c : Op) (p : Row) (j : Int) :=
  if -19≤j then (head c).testBit (j+19).toNat else (pair c p (-20-j).toNat).1.testBit 0

def cell (c : Op) (p : Row) (i t : Nat) :=
  if t<39 then (pair c p i).1.testBit t else p (site i+18)

def West (z p : Row) := ∀j< -1,z j=p j

variable {p z : Row} {c : Op} {t : Nat}

theorem header (h : West z (field c p)) : word z (-19) 18=head c%262144 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 262144=2^18 by decide,Nat.testBit_mod_two_pow]
  by_cases l : i<18
  · rw [Center.word_bit _ _ l,h _ (by omega),field,
      if_pos (by omega),show (-19+(i:Int)+19).toNat=i by omega,
      decide_eq_true l,Bool.true_and]
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short ..),Nat.testBit_mod_two_pow,
    decide_eq_false l,Bool.false_and,Bool.false_and]

theorem back (c : Op) (p : Row) (i : Nat) :
    pair c p (i+1)=(prev 39 (p (site i+18)) (pair c p i).1
      (pair c p i).2,(pair c p i).1) := by rw [pair]

theorem past (c : Op) (p : Row) (i : Nat) (h : t<39) :
    cell c p (i+1) t=((cell c p i t || (pair c p i).2.testBit t) ^^ cell c p i (t+1)) := by
  have f : (((pair c p i).1 >>> 1) % 2^38 |||
        (if p (site i+18) then 2^38 else 0)).testBit t=cell c p i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Sieve.cap,cell,Nat.add_comm 1]
    by_cases l : t+1<39
    · rw [if_pos l,decide_eq_true (by omega : t<38),
        decide_eq_false (by omega : ¬38=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<38),decide_eq_true (by omega : 38=t)];simp
  rw [cell,if_pos h,back]
  dsimp only
  rw [prev,Nat.testBit_xor,show 39-1=38 by decide,f,Nat.testBit_or]
  simp only [cell,if_pos h]

theorem pass (d : Bool) (h : West z (field c p)) (P : Row → Nat → Prop)
    (initial : word z (-19) 18=head c%262144 → P z 0)
    (advance : ∀{x t},t<39 → P x t → x (-20)=(west c).testBit t →
      ((west c).testBit t=true ∨ x (-19)=(east c).testBit t) ∧ P (step (act d t x)) (t+1)) :
    West (after z d) p ∧ ∀t≤39,P (evolve z d t) t := by
  have along (t : Nat) (l : t≤39) :
      (∀i,evolve z d t (site i)=cell c p i t) ∧ P (evolve z d t) t := by
    induction t with
    | zero =>
      refine ⟨fun i=>?_,initial (header h)⟩
      rw [evolve,h _ (by unfold site;omega),field,if_neg (by unfold site;omega),
        show (-20-site i).toNat=i by unfold site;omega,cell,if_pos (by decide)]
    | succ t ih =>
      obtain ⟨left,r⟩ := ih (by omega)
      have l0 : t<39 := by omega
      have g := advance l0 r (by
        rw [←show site 0= -20 by decide,left,cell,if_pos l0,pair])
      refine ⟨?_,g.2⟩
      intro i
      have f : (cell c p i t || evolve z d t (site i+1))=
          (cell c p i t || (pair c p i).2.testBit t) := by
        cases i with
        | zero =>
          rw [cell,if_pos l0,pair,show site 0+1= -19 by decide]
          rcases g.1 with m|m
          · dsimp only;rw [m,Bool.true_or,Bool.true_or]
          rw [m]
        | succ i =>
          rw [show site (i+1)+1=site i by unfold site;omega,left,back]
          dsimp only
          rw [cell,cell,if_pos l0,if_pos l0,back]
      rw [evolve,step,shield _ _ _ _ (by unfold site;omega),shield _ _ _ _ (by unfold site;omega),
        shield _ _ _ _ (by unfold site;omega),show site i-1=site (i+1) by unfold site;omega,
        left,left,localRule,f,past c p i l0]
      exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _
  constructor
  · intro j l
    have g := (along 39 (by decide)).1 (-2-j).toNat
    rw [cell,if_neg (by omega),show site (-2-j).toNat= -18+j by unfold site;omega,
      show (-18:Int)+j+18=j by omega] at g
    exact g
  exact fun t l=>(along t l).2

end Rule30.MovingReel.Pocket
