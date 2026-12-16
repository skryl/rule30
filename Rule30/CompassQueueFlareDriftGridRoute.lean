import Rule30.CompassQueueFlareDriftGridMask

/-! A grid with 429 sites between neighboring stations. At each 858-tick command the first low is one station farther west. A second literal site supplies the phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

def shift (n : Nat) : Int := 429*↑n
def mark (n : Nat) : Int := 597+shift n
def date (j : Nat) := 1194+858*j
def drive (x : Row) (n : Nat) := Meet.Sent (slide x (shift n)) 0
def origin (n : Nat) := 581+shift n
def odd (i : Nat) := decide (i%2=1)

theorem drive.pulse (h : drive x n) :
    Cut.PulseAt (run x 33) (origin n) false := by
  have z := Meet.Sent.leaves h
  rw [slideRun,show Mill.base (Meet.station 0)=581 by decide,Cut.PulseAt,slideWord] at z
  refine ⟨?_,z.2⟩
  intro i b
  have f := z.1 (i-shift n) (by unfold origin at b;omega)
  rw [slide,Int.sub_add_cancel] at f
  rw [f]
  unfold origin;congr 1;omega

theorem drive.route (h : drive x n) (u : j≤n) :
    Cut.PulseAt (slide (run x (1177+858*j)) (shift (n-j))) 9 (odd j) := by
  have v := h.pulse.flight (44+33*j)
  rw [←run_add,show 33+26*(44+33*j)=1177+858*j by omega,
    show origin n-13*↑(44+33*j:Nat)=9+shift (n-j) by unfold origin shift;omega,
    Bool.false_xor,show (44+33*j)%2=j%2 by omega] at v
  rw [Cut.PulseAt,slideWord]
  refine ⟨?_,v.2⟩
  intro i b
  rw [slide,v.1 _ (by omega)]
  congr 1;omega

def Site (y : Row) (r : Nat) (b : Bool) :=
  y 0=true ∧ y (2+shift r)=false ∧ y (6+shift r)=b ∧ ∀u<r,y (2+shift u)=true

theorem drive.sites (h : drive x n) (l : j≤n) :
    Site (run x (date j)) (n-j) (odd j) := by
  have z := visible (h.route l)
  rw [slideRun,←run_add,show 1177+858*j+17=date j by unfold date;omega] at z
  refine ⟨?_,z.2.1,z.2.2,?_⟩
  · have q := z.1 (0-shift (n-j)) (by unfold shift;omega)
    rw [slide,Int.sub_add_cancel,same (j:=38+39*1194) (by unfold shift Flare.phase;omega)] at q
    exact q.trans (by decide)
  intro k b
  have q := z.1 (2+shift k-shift (n-j)) (by unfold shift;omega)
  rw [slide,Int.sub_add_cancel,same (j:=40+39*1194) (by unfold shift Flare.phase;omega)] at q
  exact q.trans (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
