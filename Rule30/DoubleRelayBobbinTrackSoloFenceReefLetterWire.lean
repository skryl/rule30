import Rule30.DoubleRelayBobbinTrackSoloFenceReefPulseDoor
import Rule30.DoubleRelayBobbinTrackSoloFenceReefDrain

/-! A pulse travels on stock 15 without a refill. A sender's 001 and the generated 110 are literal three-sample words. Their absent forms both read 100. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter
open Door
open HiddenTile.Ivy.Fifo (Word)
variable {x : Row} {d y : Int} {q : Bool} {m n i j k : Nat}

/-- The two contacts of a generated letter are spatially fixed.
The sender uses three sites, and the receiver uses two. -/
def sender (x : Row) (y : Int) (t : Nat) : Word :=
  [run x (t-2) (y+3),run x (t-1) (y-1),run x t (y+2)]

def receive (x : Row) (y : Int) (t : Nat) : Word :=
  [run x (t-2) y,run x t (y+2),run x (t+1) y]

theorem signal (h : At x d q) (a : d=y+3*k) (l : 0<k) :
    sender x y (6*k)=send q ∧ receive x y (6*k)=reply q := by
  have w := h.relay (k-1)
  rw [show d-3*↑(k-1)=y+3 by omega] at w
  obtain ⟨r,u,v,_⟩ := w.contacts
  rw [show y+3-4=y-1 by omega] at u
  rw [Int.add_sub_cancel] at v
  rw [←run_add,show 6*(k-1)+4=6*k-2 by omega] at r v
  rw [←run_add,show 6*(k-1)+5=6*k-1 by omega] at u
  have z := h.endPoint a
  rw [sender,receive,r,u,v,z.live,run_add x (6*k) 1,z.pair.1]
  exact ⟨rfl,rfl⟩

theorem earlier (h : At x d q) (a : d=y+15*n) (l : j<n) (p : 0<j) :
    sender x y (30*j)=neutral ∧ receive x y (30*j)=neutral := by
  have z := h.relay (5*j-1)
  have r : d-3*↑(5*j-1)≥y+18 := by omega
  rw [sender,receive,show 30*j-2=6*(5*j-1)+4 by omega,
      show 30*j-1=6*(5*j-1)+5 by omega,show 30*j=6*(5*j-1)+6 by omega,
      show 6*(5*j-1)+6+1=6*(5*j-1)+7 by omega,run_add,run_add,run_add,run_add,
      z.far (by omega),z.far (by omega),z.far (by omega),z.far (by omega),z.far (by omega)]
  have t : stock (y+3-(d-3*↑(5*j-1))-3+3*↑(4:Nat))=true :=
    (cycle (j:=9) (by omega)).trans rfl
  have v : stock (y-1-(d-3*↑(5*j-1))-3+3*↑(5:Nat))=false :=
    (cycle (j:=8) (by omega)).trans rfl
  have u : stock (y+2-(d-3*↑(5*j-1))-3+3*↑(6:Nat))=false :=
    (cycle (j:=14) (by omega)).trans rfl
  have g : stock (y-(d-3*↑(5*j-1))-3+3*↑(4:Nat))=true :=
    (cycle (j:=6) (by omega)).trans rfl
  have f : stock (y-(d-3*↑(5*j-1))-3+3*↑(7:Nat))=false :=
    (cycle (j:=0) (by omega)).trans rfl
  rw [t,v,u,g,f]
  exact ⟨rfl,rfl⟩

/-- An unselected release from a one-bit register. Only the initial
field strictly west of the register is specified. -/
def base (i : Int) := stock (i-3)
def site (n i : Nat) : Int := 15*↑(n+i+1)
def atTurn (i : Nat) := 30*(i+1)
def field (n i : Nat) (q : Bool) := overwrite base (site n i) q

theorem ready (n i : Nat) (q : Bool) : At (field n i q) (site n i) q := by
  constructor
  · intro j l
    rw [field,overwrite,if_neg (by omega),base]
    exact cycle (by unfold site;omega)
  simp [field,overwrite]

theorem blank (n i : Nat) : field n i false=base := by
  funext j
  rw [field,overwrite]
  split
  · rename_i e
    rw [e,base,cycle (j:=14) (by unfold site;omega)]
    rfl
  rfl

theorem silent (t : Nat) : ¬bell base t := by
  have m := (ready (t+1) 0 false).station (n:=t+1+0+1) rfl
  rw [blank] at m
  exact m.1 t (by omega)

theorem still (n t : Nat) : ¬flash base (15*↑n) t := by
  have a := ready n t false
  rw [blank] at a
  exact a.early (k:=5*(t+1)) (by unfold site;omega) (by omega)

theorem heartbeat (n j : Nat) :
    sender base (15*↑n) (atTurn j)=neutral ∧ receive base 0 (atTurn j)=neutral := by
  have a := ready n j false
  rw [blank] at a
  have b := ready 0 j false
  rw [blank] at b
  rw [show atTurn j=6*(5*(j+1)) by unfold atTurn;omega]
  exact ⟨(signal a (k:=5*(j+1)) (y:=15*↑n) (by unfold site;omega) (by omega)).1,
    (signal b (k:=5*(j+1)) (y:=0) (by unfold site;omega) (by omega)).2⟩

end Letter

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
