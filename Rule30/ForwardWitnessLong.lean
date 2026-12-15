import Rule30.ForwardWitnessClock

/-!
A free pilot catches the witness. Otherwise the pilot returns
to the origin. Both tests are physical. During all long legs
the witness is strictly positive after the first tick.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardRhythm (width unit eight)
open ForwardLocal (rate)

def First (f : Nat → Prop) (t : Nat) := f t ∧ ∀ u, u<t → ¬f u

def longA (m : Mode) (w : Int) (t : Nat) : Int :=
  if m=.free then 8*t else w-t

def longB (m : Mode) (w : Int) (t : Nat) : Int :=
  match m with
  | .free | .together => w+7*t
  | .low | .lift => if t=0 then b m w else 8*t

def longStop (m : Mode) (w : Int) (t : Nat) :=
  if m=.free then pilot (longA m w t)=site (longB m w t)
  else pilot (longA m w t)=0 ∧ longA m w t%512=0

def longLength (d n : Nat) := budget d (8*unit n)

theorem longLength_eq (d n : Nat) : (longLength d n:Int)=width d n ∧
    8*(longLength d n:Int)=width d (n+1) := by
  unfold longLength
  rw [width,width,eight,rate]
  omega

theorem longBase (m : Mode) (w : Int) :
    longA m w 0=a m w ∧ longB m w 0=b m w := by
  cases m <;> simp [longA,longB,a,b]

theorem longMove (m : Mode) (w : Int) (t : Nat) :
    longA m w (t+1)-longA m w t=(if m=.free then 8 else -1) ∧
    longB m w (t+1)-longB m w t=
      (if m=.free ∨ m=.together ∨ (m=.lift ∧ t=0) then 7 else 8) := by
  cases m <;> cases t <;> simp [longA,longB,b] <;> omega

theorem longPositive {t : Nat} {w : Int} (m : Mode) (h : 0<w) (k : 0<t) :
    0<site (longB m w t) := by
  cases m <;> simp [site,longB,Nat.ne_of_gt k] <;> omega

theorem longFinal (d n : Nat) (m : Mode) :
    let t := longLength d n
    let w := width d n
    let y := width d (n+1)
    First (longStop m w) t ∧ longA m w t=a (turn m) y ∧ longB m w t=b (turn m) y := by
  obtain ⟨e,k⟩ := longLength_eq d n
  have j := positive d n
  have t : longLength d n≠0 := by omega
  have l := aligned d n
  unfold whole at l
  refine ⟨⟨?_,?_⟩,?_⟩
  · cases m <;> simp [longStop,longA,longB,site,pilot,t] <;> omega
  · intro u r
    cases m <;> simp [longStop,longA,longB,site,pilot] <;> omega
  cases m <;> simp [longA,longB,a,b,turn,t] <;> omega

end Rule30.ForwardWitness
