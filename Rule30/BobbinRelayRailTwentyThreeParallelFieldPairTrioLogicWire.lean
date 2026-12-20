import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicPrefix

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At time zero every site is a constant or one plain input bit.
Changing an assignment changes exactly the listed literal copies.
Polarity is implemented by the fixed plate after each pin.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

def lookup : List (Inst α) → Nat → Nat → Option α
  | [],_,_ => none
  | none::ls,n,i => lookup ls (n+186) i
  | some l::ls,n,i => if i=n+17 then some l.key else lookup ls (n+144) i

def wiring (outer : Bool) (f : Formula α) (z : Int) : Option α :=
  if -↑(time outer f)≤z ∧ z≤↑(offset f) then
    lookup (code f) 72 (↑(offset f)-z).toNat
  else none

theorem localWire (outer : Bool) (ls : List (Inst α)) (a a' : α → Bool) (s : Tape)
    (p : Prefix w n) (e : 2≤n) (i : Nat) :
    steps (w (part outer a ls s)) 8 i=
      match lookup ls n i with
      | some k => a k
      | none => steps (w (part outer a' ls s)) 8 i := by
  induction ls generalizing n w with
  | nil => rfl
  | cons el ls ih =>
    cases el with
    | none =>
      rw [cons,cons,emit,emit,lookup]
      have g := p.thenDo (append close)
      rw [sizeClose] at g
      exact ih g (by omega)
    | some l =>
      rw [cons,cons,emit,emit,lookup]
      let neg := l.neg ^^ outer
      have q := congrFun (switch p e neg (a l.key) (a' l.key) (part outer a ls s)) i
      rw [RingScan.replace] at q
      rw [q]
      split
      · rfl
      have g := p.thenDo (append (gate neg (a' l.key)))
      rw [sizeGate] at g
      exact ih g (by omega)

theorem wire (outer : Bool) (f : Formula α) (a a' : α → Bool) (z : Int) :
    seed outer f a z=
      match wiring outer f z with
      | some k => a k
      | none => seed outer f a' z := by
  by_cases l : -↑(time outer f)≤z ∧ z≤↑(offset f)
  · have g := placement outer f
    have t : (↑(offset f)-z).toNat<port f+1 := by omega
    rw [wiring,if_pos l,seed,seed,RingScan.row,RingScan.row,if_neg (by omega),
      if_neg (by omega),show -(z-↑(offset f))=↑(offset f)-z by omega,
      image,image,Rec.concat,Rec.concat,if_pos t,if_pos t]
    exact localWire outer (code f) a a' (control outer) boot (by decide) _
  have q : z< -↑(time outer f) ∨ ↑(offset f)<z := by omega
  rw [wiring,if_neg l,finite outer f a z q,finite outer f a' z q]

theorem literal (outer : Bool) (f : Formula α) (z : Int) :
    (∃b : Bool, ∀a,seed outer f a z=b) ∨ ∃key : α, ∀a,seed outer f a z=a key := by
  have h (a : α → Bool) := wire outer f a (fun _ => false) z
  cases g : wiring outer f z with
  | none => exact Or.inl ⟨_,fun a => by simpa only [g] using h a⟩
  | some k => exact Or.inr ⟨k,fun a => by simpa only [g] using h a⟩

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
