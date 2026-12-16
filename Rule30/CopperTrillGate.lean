import Rule30.CopperTrillSource

/-! A three-state wheel selects one of three slots per round. Each slot copies a, b and c independently. The three-state rotation is restored for every input. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

def swing (d : Bool) (r : Token) := if d then Carillon.exchange r else r

def gate (u : Pins) (i : Nat) : Token → Token :=
  if i≥30 then (if i=39 then spin else id) else
  if i%10=0 then swing u.a else
  if i%10=1 then swing u.b else
  if i%10=2 then swing u.c else
  if i%10=3 then swing true else
  if i%10=7+i/10 then spin else id

def script (u : Pins) (n : Nat) : Schedule := fun j =>
  if j<n+1 then fun _ => Carillon.Token.first else gate u ((j-(n+1))%40)

def turn (k : Nat) : Token :=
  if k%3=0 then Carillon.Token.first else if k%3=1 then second else clear

def score (u : Pins) (i : Nat) :=
  if i=0 then false else if i=1 then u.a else if i=2 then (u.a ^^ u.b)
  else if i=3 then !even u else even u

def active (b : Bool) := if b then hot else clear
def stage (k : Nat) := 2-k%3

def atSlot (u : Pins) (k i : Nat) :=
  if i≥30 then turn k else
  let j := i/10
  if i%10>7+j then turn (k+j+1)
  else if j=stage k then active (score u (i%10))
  else turn (k+j)

variable (u : Pins) (n k i : Nat)

theorem shift : turn (k+1)=spin (turn k) := by
  unfold turn
  obtain a|a|a : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  · rw [a,show (k+1)%3=1 by omega];rfl
  · rw [a,show (k+1)%3=2 by omega];rfl
  rw [a,show (k+1)%3=0 by omega];rfl

theorem invariant (z : k%3=i%3) (j : Nat) :
    atSlot u k j=atSlot u i j := by
  have e (r : Nat) : turn (k+r)=turn (i+r) := by
    rw [turn,turn,show (k+r)%3=(i+r)%3 by omega]
  have f : turn k=turn i := by rw [turn,turn,z]
  simp only [atSlot,stage,z,f,Nat.add_assoc,e]

theorem opening : atSlot u k 0=turn k := by
  have z : ∀a b c : Bool,∀d : Fin 3,atSlot ⟨a,b,c⟩ d.val 0=turn d.val := by decide
  rw [invariant u k (k%3) (by omega),z u.a u.b u.c ⟨k%3,by omega⟩]
  unfold turn
  rw [show k%3%3=k%3 by omega]

set_option maxHeartbeats 800000 in
theorem moving (e : i<39) :
    gate u i (atSlot u k i)=atSlot u k (i+1) := by
  have z : ∀a b c : Bool,∀d : Fin 3,∀r : Fin 39,
      let v := Pins.mk a b c
      gate v r.val (atSlot v d.val r.val)=atSlot v d.val (r.val+1) := by decide
  rw [invariant u k (k%3) (by omega),invariant u k (k%3) (by omega)]
  exact z u.a u.b u.c ⟨k%3,by omega⟩ ⟨i,e⟩

theorem closing : gate u 39 (atSlot u k 39)=turn (k+1) := by
  rw [shift,atSlot,if_pos (by decide)]
  rfl

theorem inside (e : i<40) :
    script u n (n+1+40*k+i)=gate u i := by
  rw [script,if_neg (by omega),show (n+1+40*k+i-(n+1))%40=i by omega]

theorem block (b : runAt (script u n) (n+1+40*k)=turn k) (e : i≤39) :
    runAt (script u n) (n+1+40*k+i)=atSlot u k i := by
  induction i with
  | zero => rw [Nat.add_zero,b,opening]
  | succ i ih => rw [←Nat.add_assoc,runAt,inside _ _ _ _ (by omega),ih (by omega),
      moving _ _ _ (by omega)]

theorem entranceState : runAt (script u n) (n+1+40*k)=turn k := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero,runAt,script,if_pos (by omega)];rfl
  | succ k ih =>
    rw [show n+1+40*(k+1)=n+1+40*k+39+1 by omega,runAt,inside _ _ _ _ (by decide),
      block _ _ _ _ ih (by decide),closing]

def wheel : Wheel where
  s := script u n
  n := n+1
  b := 40
  pos := by decide
  cyclic j h := by rw [script,script,if_neg (by omega),if_neg (by omega),
    show (j+40-(n+1))%40=(j-(n+1))%40 by omega]
  shift i := by rw [entranceState,entranceState,shift]

end Rule30.Copper.Trill
