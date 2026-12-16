import Rule30.MovingReelMarchEchoStrip

/-!
Two interleaved bits, each returning on every second block.
The output before a block's return can be inverted in a separate
diagnostic copy while leaving the other pending bit intact.
-/
namespace Rule30.MovingReel.ThreadPair
open Pulse (prev)
open Center.Reverse (word)
open ForwardLoom.Braid (view)

def west : Nat := 0x767cf7fff7
def east : Nat := 0x103000008
def head : Nat := 0x372ac

inductive Slot where
  | low | first | second | both | spare
  deriving Repr, DecidableEq

def size : Slot → Nat
  | .low => 12
  | .first => 11
  | .second => 10
  | .both => 11
  | .spare => 10

def token : Slot → Nat
  | .low => 0x84e
  | .first => 0x70e
  | .second => 0x2ce
  | .both => 0xe
  | .spare => 0x20e

def front : Slot → Bool
  | .first | .both | .spare => true
  | _ => false

def backBit : Slot → Bool
  | .second | .both => true
  | _ => false

def turn (b : Slot) (d : Bool) : Slot :=
  match b with
  | .low => if d then .second else .low
  | .first | .spare => if d then .low else .second
  | .second => if d then .both else .first
  | .both => if d then .spare else .both

theorem exchange (b : Slot) (d : Bool) :
    front (turn b d)=backBit b ∧ backBit (turn b d)=(front b ^^ d) := by
  cases b <;> cases d <;> decide +kernel

def site (i : Nat) : Int := -20-↑i

def pair : Nat → Nat × Nat
  | 0 => (west,east)
  | i+1 =>
    let p := pair i
    let last := if i<18 then head.testBit (17-i) else (pair (i-18)).1.testBit 0
    (prev 39 last p.1 p.2,p.1)
termination_by i=>i

def field (j : Int) :=
  if -19≤j then head.testBit (j+19).toNat else (pair (-20-j).toNat).1.testBit 0

def cell (i t : Nat) :=
  if t<39 then (pair i).1.testBit t else field (site i+18)

variable {t : Nat}

theorem back (i : Nat) :
    pair (i+1)=(prev 39 (field (site i+18)) (pair i).1 (pair i).2,(pair i).1) := by
  rw [pair,field]
  by_cases h : i<18
  · rw [if_pos h,if_pos (by unfold site;omega),
      show (site i+18+19).toNat=17-i by unfold site;omega]
  rw [if_neg h,if_neg (by unfold site;omega),
    show (-20-(site i+18)).toNat=i-18 by unfold site;omega]

theorem past (i : Nat) (h : t<39) :
    cell (i+1) t=((cell i t || (pair i).2.testBit t) ^^ cell i (t+1)) := by
  have f : (((pair i).1 >>> 1) % 2^38 |||
        (if field (site i+18) then 2^38 else 0)).testBit t=cell i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Sieve.cap,cell,Nat.add_comm 1]
    by_cases l : t+1<39
    · rw [if_pos l,decide_eq_true (by omega : t<38),
        decide_eq_false (by omega : ¬38=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<38),decide_eq_true (by omega : 38=t)];simp
  rw [cell,if_pos h,back]
  dsimp only
  rw [prev,Nat.testBit_xor,show 39-1=38 by decide,f,Nat.testBit_or]
  simp only [cell,if_pos h]

def West (z : Row) := ∀j< -1,z j=field j

structure Live (z : Row) (b : Slot) : Prop where
  wall : West z
  data : word z (-1) (size b)=token b

def toggle (z : Row) : Row := fun j=>if j= -8 then !(z j) else z j
def act (d : Bool) (t : Nat) (z : Row) := if t=25 ∧ d=true then toggle z else z

def evolve (z : Row) (d : Bool) : Nat → Row
  | 0 => z
  | t+1 => step (act d t (evolve z d t))

def after (z : Row) (d : Bool) := view (evolve z d 39) (-18)

variable {z : Row}

theorem shield (d : Bool) (t : Nat) (z : Row) (j : Int) (l : j< -8) :
    act d t z j=z j := by rw [act];split <;> simp only [toggle,if_neg (by omega : ¬j= -8)]

theorem header (h : West z) : word z (-19) 18=head := by
  rw [Center.words_equal (y:=field) (b:= -19) (fun i _=>h _ (by omega))]
  decide +kernel

theorem pass (d : Bool) (h : West z) (P : Row → Nat → Prop)
    (initial : word z (-19) 18=head → P z 0)
    (advance : ∀{x t},t<39 → P x t → x (-20)=west.testBit t →
      (west.testBit t=true ∨ x (-19)=east.testBit t) ∧ P (step (act d t x)) (t+1)) :
    West (after z d) ∧ ∀t≤39,P (evolve z d t) t := by
  have along (t : Nat) (l : t≤39) :
      (∀i,evolve z d t (site i)=cell i t) ∧ P (evolve z d t) t := by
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
      have f : (cell i t || evolve z d t (site i+1))=
          (cell i t || (pair i).2.testBit t) := by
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
        left,left,localRule,f,past i l0]
      exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _
  constructor
  · intro j l
    have g := (along 39 (by decide)).1 (-2-j).toNat
    rw [cell,if_neg (by omega),show site (-2-j).toNat= -18+j by unfold site;omega,
      show (-18:Int)+j+18=j by omega] at g
    exact g
  exact fun t l=>(along t l).2

end Rule30.MovingReel.ThreadPair
