import Rule30.CouplerFlareOrbit

/-! Read the same 13-bit temporal word at a fixed site for
both the first report and any repeat. -/
namespace Rule30.Coupler.FlareMark.Repeat
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false


def seen (m : Nat → Nat) (t w : Nat) :=
  ∀ j<16725,w.testBit j=if j<t then history m j 2 else false

theorem captures (m : Nat → Nat) {t z w i : Nat} (u : t+i=16725)
    (a : Top (history m t) (edge t) z) (p : seen m t w) :
    seen m 16725 (gather m i z w) := by
  induction i generalizing t z w with
  | zero =>
    rw [gather]
    rwa [show t=16725 by omega] at p
  | succ i ih =>
    rw [gather,show 16725-i=t+1 by omega,show 16724-i=t by omega]
    apply ih (show t+1+i=16725 by omega) (shifted m _ _ a)
    intro j l
    rw [observe,p j l]
    by_cases r : j=t
    · subst j
      rw [if_neg (by omega),if_pos (by omega),decide_eq_true rfl,
        Bool.true_and,Bool.false_or,←a,show edge t+↑i=2 by unfold edge;omega]
    rw [decide_eq_false r,Bool.false_and,Bool.or_false]
    congr 1
    exact propext (by omega)

theorem column (m : Nat → Nat) (j : Nat) (h : j<16725) :
    (samples m).testBit j=history m j 2 := by
  have a : Top (history m 0) (edge 0) (blocks 117) := extend 117
  have p : seen m 0 0 := by intro i _;simp
  have g := captures m (i:=16725) rfl a p j h
  rw [if_pos h] at g
  exact g

def packet (y : Nat → Row) (t : Nat) :=
  y t 2=true ∧ y (t+1) 2=false ∧ y (t+2) 2=true ∧ y (t+3) 2=true ∧
  y (t+4) 2=true ∧ y (t+5) 2=false ∧ y (t+6) 2=true ∧ y (t+7) 2=false ∧
  y (t+8) 2=true ∧ y (t+9) 2=false ∧ y (t+10) 2=false ∧ y (t+11) 2=false ∧
  y (t+12) 2=true

def patternAt (z : Nat) :=
  let hi := z &&& (z>>>2) &&& (z>>>3) &&& (z>>>4) &&& (z>>>6) &&& (z>>>8) &&& (z>>>12)
  let lo := (z>>>1) ||| (z>>>5) ||| (z>>>7) ||| (z>>>9) ||| (z>>>10) ||| (z>>>11)
  hi ^^^ (hi &&& lo)

theorem symbol (m : Nat → Nat) (t : Nat) (u : t≤16712) :
    packet (history m) t ↔ (patternAt (samples m)).testBit t=true := by
  simp only [packet,patternAt,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_xor,Nat.add_comm _ t]
  have combine : ∀ u v : Bool, (u ^^ (u && v))=true ↔ u=true ∧ v=false := by decide
  rw [combine]
  rw [column m t (by omega),
    column m (t+1) (by omega),
    column m (t+2) (by omega),
    column m (t+3) (by omega),
    column m (t+4) (by omega),
    column m (t+5) (by omega),
    column m (t+6) (by omega),
    column m (t+7) (by omega),
    column m (t+8) (by omega),
    column m (t+9) (by omega),
    column m (t+10) (by omega),
    column m (t+11) (by omega),
    column m (t+12) (by omega)]
  simp [and_assoc,and_comm,and_left_comm]

theorem noPacket (t : Nat) : ¬packet (run (board 0 false)) t := by
  rintro ⟨_,_,_,_,_,_,_,_,_,a,b,_⟩
  exact silent 0 ((Column.equivalence (ready 0 false)).mp ⟨t+9,a,b⟩)

end Rule30.Coupler.FlareMark.Repeat
