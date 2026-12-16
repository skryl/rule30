import Rule30.DoubleRelayBobbinTrackLocatorEvent
import Rule30.CompassQueueDiagonalSerial

/-! A translated Queue listener uses just one stationary column. Moving it east lets that same column detect the end of preparation before the first data aperture. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

namespace Probe
open Queue (limit)
open Queue.Diagonal (column date Column)

/-- Put the listener g sites east of ray zero. Its apertures now
occur exactly g ticks later. -/
def field (p : CTS.Program) (g : Nat) (w : Word) :=
  place ((Queue.code p).row w) (-↑g)

def due (p : CTS.Program) (g : Nat) (u : Word) (d : Nat) :=
  g+date p (limit 0 u+d)

def seen (p : CTS.Program) (g : Nat) (C : Column) (u : Word) (d : Nat) :=
  let t := due p g u d
  C t ^^ column (field p g u) t

def get (p : CTS.Program) (g : Nat) (C : Column) (u : Word) : Option Bool :=
  if seen p g C u 1 then some true else
    if seen p g C u 2 then some false else none

variable (p : CTS.Program) (g : Nat)
variable (u v : Word) (d c : Nat)

theorem ray_place :
    -(↑(due p g u d):Int)- -↑g=(Queue.panel p).tap (limit 0 u+d) := by
  rw [←Queue.Diagonal.position]
  unfold due
  omega

theorem protected_band (h : Queue.body v=2^d*c) :
    ∀i> -(↑(due p g u d):Int),field p g (u++v) i=field p g u i := by
  intro i l
  rw [field,field,place,place,Queue.encoded,Queue.encoded]
  apply Siren.preservedBand (Queue.panel p) 0 u v d c h
  rw [←ray_place p g u d]
  omega

theorem changed (h : Queue.body v=2^d*c) :
    seen p g (column (field p g (u++v))) u d=
      Siren.changed (Queue.panel p) ((Queue.panel p).deck 0 (u++v)) 0 u d := by
  unfold seen
  dsimp only
  rw [Queue.Diagonal.intercept _ (protected_band p g u v d c h),field,field,place,place,
    ray_place,Queue.encoded,Queue.encoded]
  rfl

theorem first (b : Bool) :
    seen p g (column (field p g (u++b::v))) u 1=b := by
  rw [changed p g u (b::v) 1 _ (Queue.twice _).symm,Siren.firstBit]

theorem second :
    seen p g (column (field p g (u++false::v))) u 2=true := by
  rw [changed p g u _ 2 (1+2*Queue.body v)
    (by simp [Queue.body,Bool.toNat];omega),Siren.secondBit]

theorem symbol :
    get p g (column (field p g (u++v))) u=v.head? := by
  cases v with
  | nil => simp [get,seen]
  | cons b v =>
    rw [get,first]
    cases b
    · rw [second];rfl
    rfl

/-- Appending one low gives a legal alternative initial tape. The
last required sample is the first possible distinction. -/
theorem sharp :
    let x := column (field p g u)
    let y := column (field p g (u++[false]))
    let t := due p g u 2
    (∀s<t,x s=y s) ∧ x t≠y t := by
  dsimp only
  have h := second p g u []
  exact ⟨fun s l => (Queue.Diagonal.earlier (protected_band p g u [false] 2 1 rfl) s l).symm,
    fun e => by simp [seen,e] at h⟩

end Probe

end Rule30.DoubleRelay.Bobbin.Track.Locator
