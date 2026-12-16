import Rule30.TrackChimeCrossbarRow

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! The inputs are single sites, with no copies in the rest
of the initialization, and the physical AND appears at tick 11. -/

open Steer.Motor (trigger)
open Watched (pack pack_bit)
open Packet (Has agree evolve)
open Plan.Packed (join)

variable (m r : Nat) (a b : Bool)

theorem readPatch (k : Nat) :
    install m r a b (↑(J r)+30+↑k)=((patch a b ++ rest m)[k]?).getD false :=
  ((ready m r a b).data k).trans (pack_bit _ k)

theorem pins :
    install m r a b (↑(J r)+30)=a ∧ install m r a b (↑(J r)+34)=b := by
  have e := readPatch m r a b 0
  have f := readPatch m r a b 4
  rw [show (↑(J r):Int)+30+↑(0:Nat)=↑(J r)+30 by omega] at e
  rw [show (↑(J r):Int)+30+↑(4:Nat)=↑(J r)+34 by omega] at f
  exact ⟨e,f⟩

theorem elsewhere (c d : Bool) (i : Int) (l : i≠↑(J r)+30) (u : i≠↑(J r)+34) :
    install m r a b i=install m r c d i := by
  by_cases z : i<↑(J r)
  · rw [lower _ _ _ _ _ z,lower _ _ _ _ _ z]
  by_cases v : i<↑(J r)+30
  · rw [show i=↑(J r)+↑(i-↑(J r)).toNat by omega,
      ←(ready m r a b).head.word _ (by omega),←(ready m r c d).head.word _ (by omega)]
  let k := (i-↑(J r)-30).toNat
  have e : i=↑(J r)+30+↑k := by unfold k;omega
  rw [e,readPatch,readPatch]
  by_cases t : k<29
  · rw [List.getElem?_append_left (show k<(patch a b).length from t),
      List.getElem?_append_left (show k<(patch c d).length from t)]
    have ok : ∀ x y z w : Bool,∀j : Fin 29,j.val≠0 → j.val≠4 →
        (patch x y)[j.val]?=(patch z w)[j.val]? := by decide +kernel
    rw [ok a b c d ⟨k,t⟩ (by dsimp;omega) (by dsimp;omega)]
  rw [List.getElem?_append_right (show (patch a b).length≤k from Nat.le_of_not_lt t),
    List.getElem?_append_right (show (patch c d).length≤k from Nat.le_of_not_lt t)]
  rfl

def command (a b : Bool) := 386+a.toNat+16*b.toNat

theorem literalLow : pack (memory m a b)%128=command a b%128 := by
  rw [show (128:Nat)=2^7 from rfl]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases h : k<7
  · rw [memory,pack_bit,List.getElem?_append_left (show k<(patch a b).length by
      change k<29;omega)]
    have ok : ∀x y,∀j : Fin 7,((patch x y)[j.val]?).getD false=
        (command x y).testBit j.val := by decide +kernel
    rw [ok a b ⟨k,h⟩]
  simp [h]

theorem chosen : trigger (pack (memory m a b))=(a&&b) := by
  have f : trigger (pack (memory m a b))=trigger (command a b) := by
    have := literalLow m a b
    unfold trigger
    exact decide_eq_decide.mpr (by omega)
  rw [f]
  cases a <;> cases b <;> decide

theorem gate : run (install m r a b) 11 (↑(J r)+27)=(a&&b) :=
  (ready m r a b).decision.trans (chosen m a b)

theorem after : Has (run (install m r a b) 11) (↑(J r)+31) 2 2 := by
  have u : Has (install m r a b) (↑(J r)+20) 24 (join 1 10 0x2a9 (command a b)) := by
    have e : Has (install m r a b) (↑(J r)+20) 10 0x2a9 := by
      intro i hi
      rw [show (↑(J r):Int)+20+↑i=↑(J r)+↑(20+i:Nat) by omega,
        ←(ready m r a b).head.word _ (by omega)]
      exact (by decide +kernel : ∀j : Fin 10,(0x2a9:Nat).testBit j.val=
        Steer.Motor.cruise.testBit (20+j.val)) ⟨i,hi⟩
    apply e.append (m:=14)
    intro i hi
    rw [show (↑(J r):Int)+20+↑(10:Nat)+↑i=↑(J r)+30+↑i by omega,
      readPatch,List.getElem?_append_left (show i<(patch a b).length by
        change i<29;omega)]
    exact (by decide +kernel : ∀x y,∀j : Fin 14,
      (command x y).testBit j.val=((patch x y)[j.val]?).getD false) a b ⟨i,hi⟩
  have z := (u.after (m:=2) 11 (by decide)).replace (m:=2) (b:=2) (by decide)
    (by cases a <;> cases b <;> decide +kernel)
  rwa [show (↑(J r):Int)+20+↑(11:Nat)=↑(J r)+31 by omega] at z

end Rule30.TrackChime.Crossbar
