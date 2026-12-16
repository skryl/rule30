import Rule30.TrackChimeSpindleAlarm

namespace Rule30.TrackChime.Spindle
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! Even sweeps select every 2^h-th digit. They consume
genuinely different initial words of unbounded length. -/

def core (b : Bool) : Word :=
  [false,false,true,false,true,false,false,true,false,true,true,
   true,false,true,false,false,false,true,true,true,true,false,
   true,false,false,true,false,true,true,false,false,false,false,
   true,true,false,false,true,true,true,true,true,false,true,
   false,true,b,false,false,false,false,false,false,false,false]

theorem basis (b : Bool) (k : Nat) (l : k<46) :
    (core b)[k]?=some (Steer.base (604+109*↑k)) :=
  (by decide +kernel : ∀a,∀i : Fin 46,
    (core a)[i.val]?=some (Steer.base (604+109*↑i.val))) b ⟨k,l⟩

theorem mode (b : Bool) : (core b)[46]?=some b := by cases b <;> rfl

theorem rest (b : Bool) (k : Nat) (l : 46<k) (u : k<55) :
    (core b)[k]?=some false :=
  (by decide +kernel : ∀a,∀i : Fin 55,46<i.val →
    (core a)[i.val]?=some false) b ⟨k,u⟩ l

theorem fixed (m k : Nat) :
    Steer.base (604+↑(scale m*k:Nat))=Steer.base (604+109*↑k) := by
  have a := residues m
  have e : (scale m:Int)%137=109 := by omega
  rw [Steer.base,Steer.base,Int.natCast_mul,Int.add_emod,Int.mul_emod,e,
    ←show (109:Int)%137=109 by decide,←Int.mul_emod,←Int.add_emod]
  rfl

theorem shrink (m : Nat) (b : Bool) : pick (scale m) 0 (word m b)=core b := by
  have z := large m
  have p : 0<scale m := by omega
  apply List.ext_getElem?
  intro k
  rw [pick_at_of_pos p,Nat.add_zero]
  by_cases u : k<55
  · rw [digit _ _ _ (Nat.mul_lt_mul_of_pos_left u p),data,marker]
    by_cases l : k<46
    · have a := Nat.mul_le_mul_left (scale m) (show k≤45 by omega)
      rw [if_pos (by omega),basis _ _ l,fixed]
    by_cases e : k=46
    · subst k
      rw [if_neg (by omega),if_pos (by omega),mode,
        show 604+scale m*46-(603+46*scale m)=1 by omega,pulse,if_pos rfl]
    have a := Nat.mul_le_mul_left (scale m) (show 47≤k by omega)
    rw [if_neg (by omega),if_neg (by omega),rest _ _ (by omega) u]
  have a : (core b).length=55 := by cases b <;> rfl
  rw [List.getElem?_eq_none (by rw [size];exact Nat.mul_le_mul_left _ (by omega)),
    List.getElem?_eq_none (by omega)]

theorem compact (m : Nat) (b : Bool) :
    (Latch.machine P).state (false,word m b) (depth m)=(false,core b) ∧
    iterateSource CTS.next (Latch.initial P (word m b)) (40*(scale m-1)*55)=
      Latch.initial P (core b) := by
  have a := Latch.Silence.selected_at P (word m b) (depth m) 55 (size m b)
  rw [←show scale m=2^(depth m) by rfl,shrink] at a
  exact a

end Rule30.TrackChime.Spindle
