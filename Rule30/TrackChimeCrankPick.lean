import Rule30.TrackChimeCrankData

namespace Rule30.TrackChime.Crank
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! Of the first seventeen surviving letters, only letter 14
depends on the sender. All compensating sites are ignored. -/

open Spindle (P)

def core (b : Bool) : Word := [true,true,false,false,true,false,true,false,
  false,true,false,true,false,true,b,false,false]

theorem basis (b : Bool) (k : Nat) (l : k<14) :
    (core b)[k]?=some (Steer.base (2172+123*↑k)) :=
  (by decide +kernel : ∀a,∀i : Fin 14,
    (core a)[i.val]?=some (Steer.base (2172+123*↑i.val))) b ⟨k,l⟩

theorem fixed (m k : Nat) :
    Steer.base (2172+↑(S m*k:Nat))=Steer.base (2172+123*↑k) := by
  have a := residues m
  have e : (S m:Int)%137=123 := by omega
  rw [Steer.base,Steer.base,Int.natCast_mul,Int.add_emod,Int.mul_emod,e,
    ←show (123:Int)%137=123 by decide,←Int.mul_emod,←Int.add_emod]
  rfl

theorem last (m : Nat) (b : Bool) (k : Nat) (l : 14<k) (u : k<17) :
    install m b (2172+↑(S m*k:Nat))=false := by
  have x := Nat.mul_le_mul_left (S m) (show 15≤k by omega)
  have z := Nat.mul_lt_mul_of_pos_left u (show 0<S m by have := large m;omega)
  have q := bounds m
  have r := large m
  rw [above _ _ _ (by unfold pin;omega),base,if_pos (by unfold gate;omega),
    Steer.Turn.seed,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show Steer.body true<2^32 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem shrink (m : Nat) (b : Bool) : pick (S m) 0 (word m b)=core b := by
  have z := large m
  have p : 0<S m := by omega
  apply List.ext_getElem?
  intro k
  rw [pick_at_of_pos p,Nat.add_zero]
  by_cases u : k<17
  · rw [digit _ _ _ (Nat.mul_lt_mul_of_pos_left u p)]
    by_cases l : k<14
    · have a := Nat.mul_le_mul_left (S m) (show k≤13 by omega)
      have q := bounds m
      rw [below _ _ _ (by omega),basis _ _ l,fixed]
    by_cases e : k=14
    · subst k
      rw [show (2172:Int)+↑(S m*14:Nat)=↑(pin m) by unfold pin;omega,raw]
      rfl
    rw [last _ _ _ (by omega) u]
    rcases (show k=15 ∨ k=16 by omega) with rfl|rfl <;> rfl
  have a : (core b).length=17 := rfl
  rw [List.getElem?_eq_none (by rw [size];exact Nat.mul_le_mul_left _ (by omega)),
    List.getElem?_eq_none (by omega)]

theorem compact (m : Nat) (b : Bool) :
    (Latch.machine P).state (false,word m b) (h m)=(false,core b) ∧
    iterateSource CTS.next (Latch.initial P (word m b)) (40*(S m-1)*17)=
      Latch.initial P (core b) := by
  have a := Latch.Silence.selected_at P (word m b) (h m) 17 (size m b)
  rw [←show S m=2^(h m) by rfl,shrink] at a
  exact a

end Rule30.TrackChime.Crank
