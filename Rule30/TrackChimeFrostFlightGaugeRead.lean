import Rule30.TrackChimeFrostFlightGaugeLearn

/-! Each arm stores the active profile. Wait for the calibrated
change and read the two adjacent sites at the new mark. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Arm (w : Word) (i n : Nat) := age w+n+4*unitAt i

def Read (x : Row) (e : Int) (i s : Nat) (q : List Nat) (T : Nat) (a : Int)
    (v : Bool × Bool) :=
  ∃d b c,Learn x e i d q b c ∧ c≤s ∧ Wait x e q b c s T ∧
    a=e+↑T-↑d+1 ∧ v=(run x T (a-1),run x T a)

variable {w u : Word} {i n : Nat}

theorem clocked (g : Online.At w i u n) :
    unitAt i ∣ Arm w i n ∧ 5*unitAt i≤Arm w i n := by
  have p := Nat.le_mul_of_pos_left (unitAt i) (show 0<1+Snap.pack u by omega)
  rw [Arm,g,Snap.beginTime]
  exact ⟨Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _),by omega⟩

theorem calibrated (g : Online.At w i u n) :
    3*unitAt i+Stencil.lead i≤Arm w i n := by
  have h := (clocked g).2
  have d := (Stencil.limits i).2.2
  omega

theorem sampled (g : Online.At w i u n) (q : List Nat) (T : Nat) (a : Int)
    (v : Bool × Bool) :
    Read (Ribbon.row w) (Ribbon.edge w) i (Arm w i n) q T a v ↔
    q=taps (3*i+1) ∧ Ribbon.Contact (Ribbon.row w) (Ribbon.edge w) (age w) i n T a v := by
  have z := arrives w (3*i) (Arm w i n) (3*unitAt i) (Stencil.lead i) T
    (clocked g).1 (Nat.dvd_mul_left _ _)
    (by rw [Nat.pow_succ];have h := (Stencil.limits i).2.2;unfold unitAt at h;omega)
  have t : Arm w i n+Stencil.lead i=age w+(n+Stencil.lead i+4*unitAt i) := by
    unfold Arm;omega
  constructor
  · rintro ⟨d,b,c,y,_,h,l,k⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (learned ..).mp y
    exact ⟨rfl,_,_,(Ribbon.measure ..).mpr ⟨rfl,rfl⟩,(z.mp h).trans t,l,k⟩
  rintro ⟨rfl,d,h,m,l,k,j⟩
  obtain ⟨rfl,rfl⟩ := (Ribbon.measure ..).mp m
  exact ⟨_,_,_,(learned ..).mpr ⟨rfl,rfl,rfl,rfl⟩,calibrated g,z.mpr (l.trans t.symm),k,j⟩

theorem date (g : Online.At w i u n) {q : List Nat} {T : Nat} {a : Int} {v : Bool × Bool}
    (y : Read (Ribbon.row w) (Ribbon.edge w) i (Arm w i n) q T a v) :
    T=Arm w i n+Stencil.lead i ∧ Stencil.readPair v=u.head? := by
  obtain ⟨l,_,rfl⟩ := (Ribbon.contact ..).mp ((sampled g ..).mp y).2
  rw [Stencil.instant,Nat.mul_one] at l
  exact ⟨by unfold Arm;omega,Stencil.pairLaw g _⟩

end Rule30.TrackChime.Frost.Flight.Gauge
