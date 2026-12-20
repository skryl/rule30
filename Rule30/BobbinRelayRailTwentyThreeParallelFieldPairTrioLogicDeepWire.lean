import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicDeepPhysical

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every variable cell is a bare unsigned bit. All remaining sites are constants.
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

namespace Deep

theorem switch (p : Prefix w n) (e : 2≤n) (neg value alt : Bool) (s : Tape) :
    steps (w (assemble (gate neg value) s)) 8=
    RingScan.replace (steps (w (assemble (gate neg alt) s)) 8) (n+59) value := by
  have g := p.thenDo (append [.a,.a,.a])
  have l : 2≤n+span [.a,.a,.a] := by omega
  exact one (s:=assemble (trim neg) s) (b:=alt) (d:=value) l
    (g.endAt (assemble (.pin alt::trim neg) s)) (g.same _ _)
    (g.endAt (assemble (.pin value::trim neg) s))

def lookup : List (Op α) → Nat → Nat → Option α
  | [],_,_ => none
  | .endGroup::ls,n,i => lookup ls (n+186) i
  | .endTerm::ls,n,i => lookup ls (n+104) i
  | .input l::ls,n,i => if i=n+59 then some l.key else lookup ls (n+290) i

def wiring (outer : Bool) (f : Circuit α) (z : Int) : Option α :=
  if -↑(time outer f)≤z ∧ z≤↑(offset f) then
    lookup (code f) 86 (↑(offset f)-z).toNat
  else none

theorem localWire (outer : Bool) (ls : List (Op α)) (a a' : α → Bool) (s : Tape)
    (p : Prefix w n) (e : 2≤n) (i : Nat) :
    steps (w (part outer a ls s)) 8 i=
      match lookup ls n i with
      | some k => a k
      | none => steps (w (part outer a' ls s)) 8 i := by
  induction ls generalizing n w with
  | nil => rfl
  | cons el ls ih =>
    cases el with
    | endGroup =>
      rw [cons,cons,encode,encode,lookup]
      have g := p.thenDo (append reset)
      rw [sizeReset] at g
      exact ih g (by omega)
    | endTerm =>
      rw [cons,cons,encode,encode,lookup]
      have g := p.thenDo (append stop)
      rw [sizeStop] at g
      exact ih g (by omega)
    | input l =>
      rw [cons,cons,encode,encode,lookup]
      let neg := l.neg ^^ !outer
      have q := congrFun (switch p e neg (a l.key) (a' l.key) (part outer a ls s)) i
      rw [RingScan.replace] at q
      rw [q]
      split
      · rfl
      have g := p.thenDo (append (gate neg (a' l.key)))
      rw [sizeGate] at g
      exact ih g (by omega)

theorem wire (outer : Bool) (f : Circuit α) (a a' : α → Bool) (z : Int) :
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
    exact localWire outer (code f) a a' (assemble leave (control outer))
      (w:=fun s => init (assemble enter s)) (n:=86)
      (boot.thenDo (append enter)) (by decide) _
  have q : z< -↑(time outer f) ∨ ↑(offset f)<z := by omega
  rw [wiring,if_neg l,finite outer f a z q,finite outer f a' z q]

theorem literal (outer : Bool) (f : Circuit α) (z : Int) :
    (∃b : Bool, ∀a,seed outer f a z=b) ∨ ∃key : α, ∀a,seed outer f a z=a key := by
  have h (a : α → Bool) := wire outer f a (fun _ => false) z
  cases g : wiring outer f z with
  | none => exact Or.inl ⟨_,fun a => by simpa only [g] using h a⟩
  | some k => exact Or.inr ⟨k,fun a => by simpa only [g] using h a⟩

end Deep

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
