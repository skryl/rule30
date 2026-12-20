import Rule30.TrackSpoolBellEdit
import Rule30.TrackSpoolFiveBoundary
import Rule30.TrackSpoolFiveRead

/-!
A single encoding and run for the observations, the fixed-site alarm
and the comparison with the literal eight-rule program. No part of
the alarm needs the readout schedule. The scheduled observer still
uses the depth and input length, two phase bits and local selectors per
lane at the late observations.
-/
namespace Rule30.TrackSpool.Bell
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Second (span time top calendar)
set_option Elab.async false
set_option maxHeartbeats 2400000

def base (r m : Nat) := span r*m+r
def whenAt (r m i : Nat) := time (base r m+i)
def locate (r m : Nat) := position r (base r m+4) m
def code (r : Nat) := Clear.place (2*r+5) (locate r)
def device (d : Nat) := code (Depth.radius d)
def date (d m i : Nat) := calendar d (base (Depth.radius d) m) i
def read (x : Row) (d m i : Nat) :=
  let r := Depth.radius d
  Five.decode x (locate r m) r d (base r m) m i
def Valid (d : Nat) (bs : Word) :=
  bs≠[] ∧ (bs.count false≤2 ∨ 0<d ∧ bs.count false≤4)

variable {r d e i : Nat} {bs : Word}

theorem actual (r : Nat) (bs : Word) :
    (code r).row bs=start r (base r bs.length+4) bs :=
  Clear.placed _ _ _

theorem mark (r : Nat) (bs : Word) (j : Nat) (h : j<bs.length) :
    (code r).row bs (Clear.site (locate r bs.length) (2*r+5) j)=bs[j] :=
  Clear.atBit (by omega) _ _ h

theorem ordinary (d : Nat) (bs : Word) :
    (device d).row bs=Second.load (locate (Depth.radius d) bs.length) (Depth.radius d) bs :=
  actual _ _

theorem ordered (d m i : Nat) : date d m i<date d m (i+1) :=
  Second.increasingTime (Nat.le_refl _) (by unfold base;omega) _

theorem shown (d : Nat) (ne : bs≠[]) (l : bs.count false≤4) (h : i≤2*d+7) :
    read (run ((device d).row bs) (date d bs.length i)) d bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  rw [ordinary]
  exact Five.all (e:=base (Depth.radius d) bs.length) (locate (Depth.radius d) bs.length) ne l
    (Nat.le_refl _) (by unfold base;omega) h

theorem before (d : Nat) (bs : Word) (t : Nat) (l : t≤date d bs.length (2*d+7)) :
    ¬low ((device d).row bs) t := by
  have g (m : Nat) : date d m (2*d+7)=whenAt (Depth.radius d) m 3 := by
    rw [date,calendar,if_neg (by omega),show 2*d+7-(2*d+4)=3 by omega];rfl
  rw [g,whenAt] at l
  rw [device,actual]
  exact early (by unfold base;omega) (by omega) l

theorem physical (ne : bs≠[]) (d : Nat) :
    rings ((device d).row bs) ↔ 0<bs.count false := by
  rw [device,actual]
  exact alarm ne (by have := Depth.tall d;omega) (by unfold base;omega)

theorem source (h : Valid d bs) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ 0<bs.count false := by
  rcases h with ⟨ne,l|⟨p,l⟩⟩
  · exact Second.halts d ne (by simpa [Second.Count.fits,Second.Count.val] using l)
  exact Five.halts p ne l

theorem correct (h : Valid d bs) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ rings ((device d).row bs) :=
  (source h).trans (physical h.1 d).symm

theorem simultaneous (h : Valid d bs) :
    let x := (device d).row bs
    (∀ i≤2*d+7,read (run x (date d bs.length i)) d bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i)) ∧
    (∀ t≤date d bs.length (2*d+7),¬low x t) ∧
    (Halts CTS.next CTS.halted (Depth.source d bs) ↔ rings x) :=
  ⟨fun _ => shown d h.1 (by rcases h.2 with l | ⟨_,l⟩ <;> omega),before d bs,correct h⟩

theorem diagnostic (ne : bs≠[]) (d : Nat) :
    let r := Depth.radius d
    let e := base r bs.length
    let v := e+4
    let y := toggle r (e+3) v bs
    let x := (device d).row bs
    (∀ t<due v,y t 0=run x t 0) ∧ (check y (time v+18) ↔ ¬low x (time v+18)) := by
  dsimp only
  rw [device,actual]
  exact ⟨fun t l => insensitive _ _ _ _ _ t l,
    reversal ne (by have := Depth.tall d;omega) (by unfold base;omega) (by omega)⟩

theorem failure : rings ((device 0).row Five.exampleWord) ∧
    ¬Halts CTS.next CTS.halted (Depth.source 0 Five.exampleWord) :=
  ⟨(physical (by decide) _).mpr (by decide),Five.exception.1⟩

end Rule30.TrackSpool.Bell
