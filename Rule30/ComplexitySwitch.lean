import Rule30.BobbinLogicTailPrimeWeightBoard
import Rule30.ComplexityActions

/-!
A conditional logspace construction. Only `reflect` is hypothetical.
It exchanges markers 0 and 2 precisely at a zero count. Every ordinary
instruction has the actual semantics proved by Weight.Op.step.
-/
namespace Rule30.Complexity.Switch
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Actions (Cell)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500
set_option Elab.async false

abbrev Reg := Cell × Nat
inductive Cmd
  | physical (op : Weight.Op)
  | reflect

open Cmd

def flip (i : Cell) : Cell :=
  if i=0 then 2 else if i=2 then 0 else i

def step : Cmd → Reg → Option Reg
  | .physical p,(a,i) => if p.sub a≤i then some (p.next a,p.value a i) else none
  | .reflect,(a,n) =>
    if a=0 ∨ a=2 then some (if n=0 then flip a else a,n) else none

abbrev Code := List Cmd
def go : Code → Reg → Option Reg
  | [],r => some r
  | c::w,r => (step c r).bind (go w)

theorem append (u v : Code) (r : Reg) :
    go (u++v) r=(go u r).bind (go v) := by
  induction u generalizing r with
  | nil => rfl
  | cons c w ih =>
    rw [List.cons_append,go,go]
    cases step c r <;> simp [ih]

theorem follows {u : Code} {r s : Reg} (q : go u r=some s) (v : Code) :
    go (u++v) r=go v s := by rw [append,q];rfl

theorem actual (v : List Weight.Op) (a : Cell) (n : Nat) (h : Weight.Safe v a n) :
    go (v.map physical) (a,n) = some (Weight.mode v a, Weight.amount v a n) := by
  induction v generalizing a n with
  | nil => rfl
  | cons p v ih =>
    rw [List.map_cons,go,step,if_pos (show p.sub a≤n from h.1)]
    exact ih _ _ h.2

def pin (b : Bool) := physical (.pin b)
def up (i : Cell) := physical (.inc i)
def down (i : Cell) := physical (.dec i)

def across : Code := [pin false,pin true,pin false,pin true,pin false,pin true]
def test (b : Bool) : Code := [pin false,pin b,pin false,pin false,pin false]

def cursor : Int → Reg
  | .ofNat n => (0,n)
  | .negSucc n => (2,n)

def retreat : Code := [up 2,reflect,down 0]
def advance : Code := [up 0,reflect,down 2]

theorem backward (x : Int) : go retreat (cursor x)=some (cursor (x-1)) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n+1)-1=Int.ofNat n by change (↑(n+1:Nat):Int)-1=↑n;omega]
      cases n <;> rfl
  | negSucc n =>
    rw [show Int.negSucc n-1=Int.negSucc (n+1) by omega]
    cases n <;> rfl

theorem forward (x : Int) : go advance (cursor x)=some (cursor (x+1)) := by
  cases x with
  | ofNat n =>
    rw [show Int.ofNat n+1=Int.ofNat (n+1) by change (↑n:Int)+1=↑(n+1:Nat);omega]
    cases n <;> rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega]
      cases n <;> rfl

/-- Move both live labels away from the boundary before an unconditional
test. A second unconditional test makes a high pin mean exchange. -/
def via (p : Cmd) (b : Bool) : Code := test b++p::test b

def lift (p : Cmd) (b : Bool) : Code :=
  via p b++(across++(via p b++across))

def choose (b : Bool) : Code :=
  lift (up 4) b++(reflect::(lift (down 4) b++[reflect]))

def swap (i x : Int) := if x=i then i+1 else if x=i+1 then i else x

theorem pins (v : List Bool) (a : Cell) (n : Nat) :
    go (v.map pin) (a,n)=some (Finger.result v a,n) := by
  induction v generalizing a with
  | nil => rfl
  | cons b v ih =>
    rw [List.map_cons,go,pin,step,if_pos (show (Weight.Op.pin b).sub a ≤ n from Nat.zero_le n)]
    exact ih (Finger.update b a)

def transpose (a : Cell) := if a=2 then (4:Cell) else if a=4 then 2 else a

theorem tested (b : Bool) (a : Cell) (n : Nat) :
    go (test b) (a,n)=some (if b then transpose a else a,n) := by
  have e : ∀ (b : Bool) (a : Cell), Finger.result [false,b,false,false,false] a=
      if b then transpose a else a := by decide +kernel
  rw [←e]
  exact pins [false,b,false,false,false] a n

theorem crossed (a : Cell) (n : Nat) :
    go across (a,n)=some (flip a,n) := by
  have e : ∀ (a : Cell), Finger.result [false,true,false,true,false,true] a=flip a := by
    decide +kernel
  rw [←e]
  exact pins [false,true,false,true,false,true] a n

theorem inc4 (a : Cell) (n : Nat) :
    step (up 4) (a,n)=some (a,n+(if a=4 then 1 else 0)) := by
  rw [up,step,if_pos (show (Weight.Op.inc 4).sub a≤n from Nat.zero_le _)]
  rfl

theorem dec4 (a : Cell) (n : Nat) :
    step (down 4) (a,n+(if a=4 then 1 else 0))=some (a,n) := by
  have e : (Weight.Op.dec 4).sub a=(if a=4 then 1 else 0) := rfl
  rw [down,step,e,if_pos (by omega),Weight.Op.value,e]
  change some (a,n+(if a=4 then 1 else 0)+0-(if a=4 then 1 else 0))=_
  rw [Nat.add_zero,Nat.add_sub_cancel]

theorem rise (b : Bool) (n : Nat) (a : Cell) (h : a=0 ∨ a=2) :
    go (via (up 4) b) (a,n)=some (a,n+(if a=2 then b.toNat else 0)) := by
  rw [via,follows (tested b a n),go,inc4,Option.some_bind,tested]
  rcases h with rfl|rfl <;> cases b <;> rfl

theorem sink (b : Bool) (n : Nat) (a : Cell) (h : a=0 ∨ a=2) :
    go (via (down 4) b) (a,n+(if a=2 then b.toNat else 0))=some (a,n) := by
  rw [via,follows (tested b a _),go,show (if a=2 then b.toNat else 0)=
    (if (if b then transpose a else a)=4 then 1 else 0) by
      rcases h with rfl|rfl <;> cases b <;> rfl,dec4,Option.some_bind,tested]
  rcases h with rfl|rfl <;> cases b <;> rfl

theorem lifted (b : Bool) (n : Nat) (a : Cell) (h : a=0 ∨ a=2) :
    go (lift (up 4) b) (a,n)=some (a,n+b.toNat) := by
  have p : flip a=0 ∨ flip a=2 := by rcases h with rfl|rfl <;> decide
  rw [lift,follows (rise b n a h),follows (crossed a _),follows (rise b _ _ p),crossed]
  rcases h with rfl|rfl <;> rfl

theorem lowered (b : Bool) (n : Nat) (a : Cell) (h : a=0 ∨ a=2) :
    go (lift (down 4) b) (a,n+b.toNat)=some (a,n) := by
  have p : flip a=0 ∨ flip a=2 := by rcases h with rfl|rfl <;> decide
  let m := n+(if flip a=2 then b.toNat else 0)
  have e : n+b.toNat=m+(if a=2 then b.toNat else 0) := by
    rcases h with rfl|rfl <;> rfl
  rw [lift,e,follows (sink b m a h),follows (crossed a m)]
  unfold m
  rw [follows (sink b n _ p),crossed]
  rcases h with rfl|rfl <;> rfl

theorem exchange (a : Cell) (n : Nat) (h : a=0 ∨ a=2) :
    step reflect (a,n)=some (if n=0 then flip a else a,n) := by
  rw [step,if_pos h]

theorem select (b : Bool) (x : Int) :
    go (choose b) (cursor x)=some (cursor (if b then swap (-1) x else x)) := by
  have aux (a : Cell) (n : Nat) (h : a=0 ∨ a=2) :
      go (choose b) (a,n)=
        some (if b && decide (n=0) then flip a else a,n) := by
    let c := if n+b.toNat=0 then flip a else a
    have l : c=0 ∨ c=2 := by unfold c;split;rcases h with rfl|rfl <;> decide;exact h
    rw [choose,follows (lifted b n a h),go,exchange _ _ h,Option.some_bind]
    change go (lift (down 4) b++[reflect]) (c,n+b.toNat)=_
    rw [follows (lowered b n c l),go,exchange _ _ l,Option.some_bind,go]
    unfold c
    rcases h with rfl|rfl <;> cases b <;> cases n <;> rfl
  cases x with
  | ofNat n =>
    rw [cursor,aux _ _ (by decide)]
    cases n with
    | zero => cases b <;> rfl
    | succ n =>
      have e : swap (-1) (Int.ofNat (n+1))=Int.ofNat (n+1) := by
        have p : 0<Int.ofNat (n+1) := by change (0:Int)<↑(n+1:Nat);omega
        unfold swap
        rw [if_neg (by omega),if_neg (by omega)]
      rw [e]; cases b <;> rfl
  | negSucc n =>
    rw [cursor,aux _ _ (by decide)]
    cases n with
    | zero => cases b <;> rfl
    | succ n =>
      have e : swap (-1) (Int.negSucc (n+1))=Int.negSucc (n+1) := by
        unfold swap
        rw [if_neg (by omega),if_neg (by omega)]
      rw [e]; cases b <;> rfl

end Rule30.Complexity.Switch
