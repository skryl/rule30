import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardInstall

/-!
The western background of a finite stationary program is the same
alternating pair on every input. Its explicit bound includes all
three inverse preparations. The right side is a translated copy of
the actual source.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open HiddenTile.Restart (Past)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1200000
set_option maxRecDepth 4100

variable {x y : Row} {j p : Int} {T L : Nat} {w : ListOf} {b : Bool}

theorem westOf (a : 12∣T) (u : j%2=0) (h : Past (Contact.launch y) p) (e : p≤7) :
    Past (entry x y j T) (p-576-4*↑(nominal T)) := by
  let s := edge j T
  let q := p-(200-s)
  have c : s%2=0 := by unfold s edge west;omega
  have z : Past (receiver s y) q := by
    intro i l
    rw [receiver,view,h _ (by unfold q at l;omega),show (7-(s-193)+i)%2=i%2 by omega]
  have d := Zero.background z (j:=s-193) (T:=42) (by unfold q;omega) (by decide) Port.drive
  have v : Past (Port.target s (receiver s y)) (q-126) := by
    intro i l
    rw [Port.target,if_pos (by unfold q at l;omega)]
    exact d _ (by omega)
  have k := Drive.background (j:=s) (T:=nominal T) v (by unfold q;omega)
    (by unfold nominal;omega) (line x j (length T))
  intro i l
  change lane x (receiver s y) j T (s-193-7+↑(date T)+i)=_
  have f := k (s-193-7+↑(date T)+i) (by unfold q date;omega)
  rw [show (s-193-7+↑(date T)+i)%2=i%2 by unfold date nominal;omega] at f
  exact f

def scaled (x y : Row) (T : Nat) (w : ListOf) (m : Nat) :=
  entry (Meter.mount x T (cap (chain m w))) y (site T m w.length) (epoch T m w.length)

theorem finiteAt (m : Nat) (h : Bank.Boot x T L b) (d : 0≤count w b) (v : List Write.Op) :
    Past (scaled x (Contact.program v) T w m)
      (-987-1152*↑v.length-4*↑(nominal (epoch T m w.length))) := by
  have q : span m w.length%2=0 := by
    unfold span
    rw [Nat.add_mod,Nat.mul_mod,show (2644+5216*m)%2=0 by omega]
    simp
  have a : site T m w.length%2=0 := by
    unfold site register Bank.register Bank.start Bank.port
    omega
  have u := westOf (x:=Meter.mount x T (cap (chain m w))) (across h m w d).1 a
    (Contact.finite_west v) (by omega)
  rw [show -411-1152*↑v.length-576=(-987:Int)-1152*↑v.length by omega] at u
  exact u

theorem finite (h : Bank.Boot x T L b) (d : 0≤count w b) (v : List Write.Op) :
    Past (install x (Contact.program v) T w)
      (-987-1152*↑v.length-4*↑(nominal (epoch T 1 w.length))) := by
  exact finiteAt 1 h d v

theorem eastOf (x y : Row) (T : Nat) (w : ListOf) (i : Int)
    (l : 0≤i+shift T w.length) :
    install x y T w i=x (i+shift T w.length) := by
  have p := east x y T w _ l
  rwa [moved,view,show -(shift T w.length)+(i+shift T w.length)=i by omega] at p

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
