import Rule30.TrackSpoolQuotientDelayInkGuard
import Rule30.TrackSpoolQuotientDelayInkCold

/-!
The two commands and the protected tail share the parity separator.
The same finite board supplies all three. The observer needs no
arithmetic to recover any of their individual bits.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread.Ink
open Order (Word)
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def meter (n : Nat) := standard.pos (1+n)
def loc (k : Nat) := standard.site (1+k)
def atPort (v : Code) (n : Nat) :=
  frame (board v (meter n)) (time v (meter n))
def Keeps (x : Row) (w : Word) := ∀k (h : k<w.length), x (loc k)=w[k]
def Guard (x : Row) (w : Word) := ∀k<w.length,Quiet x (loc k)

def Charged (v : Code) (a b : Bool) (w : Word) :=
  Pace.Halve.value v=a.toNat+2*(delay b+standard.pack 1 w)

variable {v : Code} {a b : Bool} {w : Word}

theorem small (b : Bool) : delay b<room wide 1 := by
  have e : 2^5≤2^(wide 0+1) := Nat.pow_le_pow_right (by decide) (by rw [wide];decide)
  rw [room]
  cases b <;> unfold delay <;> simp <;> omega

theorem low16 (w : Word) : 16 ∣ standard.pack 1 w := by
  have e : 4≤standard.pos 1 := by
    have u : standard.pos 0<standard.pos 1 := standard.grows 0
    have y : standard.pos 0=293 := rfl
    omega
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 e) (standard.multiple 1 w)

theorem current (h : Charged v a b w) :
    Strip (atPort v w.length) (-10) 37 (header a b) := by
  have e : (Pace.Halve.value v)/2=delay b+standard.pack 1 w := by
    rw [h]
    cases a <;> simp <;> omega
  have k : parity (Pace.Halve.value v)=a := by
    rw [h,parity]
    cases a <;> simp <;> omega
  have g : 4≤meter w.length := by
    have u := standard.ordered (show 0<1+w.length by omega)
    have y : standard.pos 0=293 := rfl
    unfold meter
    omega
  have z : 16 ∣ Pace.age (align v (meter w.length)) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 g) (neutral _ _).1
  have f := Pace.Charge.large start 164 (align v (meter w.length))
  rw [(neutral v _).2,k] at f
  refine join (ready v _ b ?_) f
  have d := low16 w
  rw [e]
  omega

theorem carry (h : Charged v a b w) :
    Keeps (atPort v w.length) w := by
  intro k l
  have e : (Pace.Halve.value v)/2=delay b+standard.pack 1 w := by
    rw [h]
    cases a <;> simp <;> omega
  rw [atPort,meter,loc,Layout.site,Spread.read _ _ _
      (standard.ordered (show 1+k<1+w.length by omega)),e]
  exact standard.read 1 _ (small b) w k l

theorem protect (h : Charged v a b w) :
    Guard (atPort v w.length) w := by
  intro k l u d m
  let i := wide (1+k)
  have o : i<meter w.length := standard.ordered (by omega : 1+k<1+w.length)
  have r : 36<dial.tap i := by
    have a1 := far k
    change (0:Int)-1-↑(dial.tap i)< -36 at a1
    have a2 := atLeast i
    have a3 : 293<i := standard.ordered (show 0<1+k by omega)
    omega
  let s := dial.tap i-u
  have j : loc k+↑u=(0:Int)-1-↑s := by
    change (0:Int)-1-↑(dial.tap i)+↑u=_
    unfold s
    omega
  have p : s<dial.tap i := by unfold s;omega
  have g : dial.tap i≤s+26 := by unfold s;omega
  have q := congrFun (physical (placed v (meter w.length)).1) s
  rw [armed] at q
  rw [j]
  apply q.trans
  have e : (Pace.Halve.value v)/2=delay b+standard.pack 1 w := by
    rw [h]
    cases a <;> simp <;> omega
  obtain ⟨z,y⟩ := (neutral v (meter w.length)).1
  rw [time,Pace.Halve.time,(neutral v _).2,e,y,Nat.add_comm (2^_ * z)]
  have f (r : Nat) : lens (dial.state r)=flow (146+68*r) seed := by
    simp only [lens,Odometer.Clock.state,dial]
    rw [laps,Time.twice,Nat.add_comm 146,roll]
  rw [←f,stable _ _ _ _ (Nat.lt_trans p (dial.increasing o)),f]
  exact margin (i:=1) (by decide) (small b) _ k l p g

end Rule30.TrackSpool.Quotient.Delay.Spread.Ink
