import Rule30.QueueDialAriaVoltage

/-! The two-opportunity western contact sees every high and no lows, at any rank through the quota, including echoes. The tested sites lie strictly west of the instantaneous moving source. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000
open Cantor (layout boost pace count address slot bundle delay row stride crossing)
open TrackSignal.West (Contact PairHit)


variable (P w : Word) (h j : Nat)
def whenAt (v : Word) (k : Nat) := stamp P w h j 139 v k
def site (v : Word) (k : Nat) := address P w h j+↑(whenAt P w h j v k)
def packet (v : Word) (k : Nat) := run (row P w h) (whenAt P w h j v k)

theorem sent (l : j≤h) (v : Word) (k : Nat) :
    packet P w h j v k (site P w h j v k)=v.headD true :=
  direct P w h j 139 l (by decide) v k

theorem aperture (l : j≤h) (v : Word) (k : Nat) :
    let x := packet P w h j v k
    let z := site P w h j v k
    x (z+1)=false ∧ x (z+2)=false ∧ x (z+3)=false := by
  intro x z
  have a (i : Int) (g : 0<i) : x (z+i)=panel P w h j 139 (point P w h j 139+i) := by
    have b : picture P w h j 139 v k (address P w h j+i)=picture P w h j 139 ten 0 (address P w h j+i) := by
      rw [fixedEast _ _ _ _ _ _ _ _ (by omega),fixedEast _ _ _ _ _ _ _ _ (by omega)]
    rw [issued P w h j 139 l,picture,frame,frame] at b
    unfold x packet z site panel point whenAt
    rw [Int.add_right_comm (address P w h j) _ i,Int.add_right_comm (address P w h j) (↑(moment P w h j 139)) i]
    exact b
  rw [a 1 (by decide),a 2 (by decide),a 3 (by decide)]
  exact (clear P w h j l).2.2

theorem heard (l : j≤h) (v : Word) (k : Nat) :
    let x := packet P w h j v k
    let z := site P w h j v k
    (PairHit x z ↔ v.headD true=true) ∧ ¬(Contact x z ∧ Contact (Rule30.step x) (z+1)) := by
  intro x z
  have f := aperture P w h j l v k
  have a := TrackSignal.West.pair x z f.1 f.2.1
  rw [show x z=v.headD true from sent P w h j l v k] at a
  exact a

theorem low (l : j≤h) (v : Word) (k : Nat) : ¬PairHit (packet P w h j (false::v) k) (site P w h j (false::v) k) :=
  mt (heard P w h j l (false::v) k).1.mp (by change false≠true;decide)

theorem launch (l : j≤h) :
    whenAt P w h j ten 0=moment P w h j 139 ∧
    site P w h j ten 0=point P w h j 139 := by
  have b : whenAt P w h j ten 0=moment P w h j 139 := by
    rw [whenAt,stamp,Nat.mul_zero,Nat.add_zero,(sense _ _ _ _ _ _ l).mpr rfl];rfl
  exact ⟨b,by rw [site,b,point]⟩

theorem receipt (l : j≤h) :
    let x := panel P w h j 139
    let z := point P w h j 139
    Contact x z ∧ Rule30.step x (z-1)=true ∧
      Rule30.step (TrackSignal.West.off x z) (z-1)=false := by
  intro x z
  have d : Contact x z := (TrackSignal.West.contact x z).mpr ⟨(clear P w h j l).2.1,high P w h j l⟩
  have a : x (z-2)=false := (clear P w h j l).1
  have e := d.2
  rw [a] at e
  exact ⟨d,Bool.eq_not_of_ne e,(TrackSignal.West.veto d).1.trans a⟩

theorem real (l : j≤h) (k : Nat) :
    let t := lane P w h j 139
    let s := date P w h j t j+pace P w h*(2^j+k*2^(j+2))
    let x := run (row P w h) s
    let z := (clock P w h j t).tap (j+1)+↑s
    x z=(tapeAt (program P) w j).headD true ∧
      (PairHit x z ↔ (tapeAt (program P) w j).headD true=true) := by
  intro t s x z
  let v := tapeAt (program P) w j
  have q : s=whenAt P w h j v k := by
    rw [whenAt,stamp,←showing]
    change date P w h j t j+pace P w h*(2^j+k*2^(j+2))=date P w h j t j+stride P w h j+_
    rw [stride,Nat.mul_add,Nat.pow_add,show 2^2=4 by decide,Nat.mul_comm k,←Nat.mul_assoc,
      ←Nat.mul_assoc (pace P w h) _ 4,Nat.mul_comm _ 4,Nat.add_assoc]
  have y : z=site P w h j v k := by rw [site,←q];unfold z;rw [rank]
  have b : x=packet P w h j v k := by unfold x;rw [q];rfl
  rw [y,b]
  exact ⟨sent P w h j l v k,(heard P w h j l v k).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
