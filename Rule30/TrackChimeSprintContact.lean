import Rule30.TrackChimeSprintWindow

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! The raw landing x=276…280 and the actual Octet aperture.
A full calibrated strip is sufficient for a solitary gate. An
already-running receiver imposes additional past constraints. -/

open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open TagRelay.Apex.Beacon.Long (test count)

variable {x y : Row} {b : Bool} {d j t m : Nat}

def input (x : Row) (t : Nat) (d : Nat) := view (run x t) (276+↑d)
def endpoint (x : Row) (t : Nat) := view (run x t) 276

theorem aperture (l : D*D≤d) (s : j<2)
    (g : Band (input x t d) d j b) :
    Has (endpoint x (t+elapsed d j)) 0 5 (Courier.word b) := by
  unfold input at g
  have v := transit l s g
  rw [Int.add_sub_cancel] at v
  exact v

theorem read (g : Has x 0 5 (Courier.word b)) : x 0=false ∧ Octet.read x=b := by
  have p : Courier.Port x x b := ⟨fun _ _ => rfl,g⟩
  exact ⟨(Courier.window p).1,Courier.transmitted p⟩

theorem contact (g : Courier.Port x (Octet.target y) b) :
    Ready (view (run x 830) (-276)) y (Octet.branch b) := by
  have h : Has x 0 2 2 := by
    intro k l
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact (Courier.window g).1.symm
    exact (Courier.window g).2.1.symm
  have p := Octet.contact g.1 h
  rwa [(read g.2).2] at p

theorem isolated (l : D*D≤d) (s : j<2) (y east : Row) (b : Bool) :
    Ready (view (run (row d j (Octet.target y) b east) (elapsed d j+830))
      (-↑d-276)) y (Octet.branch b) := by
  have h := contact (unedited l s (Octet.target y) east b)
  have e (x : Row) : view (run (view (run x (elapsed d j)) (-↑d)) 830) (-276)=
      view (run x (elapsed d j+830)) (-↑d-276) := by
    funext k
    rw [Fir.view_run,←run_add,view,view,view]
    congr 1;omega
  rwa [e] at h

theorem window (g : Has (endpoint x (1048576*m+13732)) 0 5 (Courier.word b)) :
    Octet.asked x m ∧ Octet.bit x m=b := by
  have v := read g
  rw [endpoint,run_add] at v
  rw [Octet.asked,run_add]
  exact ⟨v.1,v.2⟩

variable {P w : Word} {H : Prop} {n : Nat} (a : Cycle.Board P w)

def launch (i j : Nat) :=
  Band (input a.x (a.tick i) (distance a i)) (distance a i) j (a.bit i)

theorem dated (i : Nat) (e : delivery a i=Trio.date 0 n) (j : Nat) :
    a.tick i+elapsed (distance a i) j=1048576*(2*n+j)+13732 := by
  unfold delivery Trio.date at e
  unfold elapsed
  omega

theorem arrives (h : Latch.Emitter P w H) (i : Nat) (e : delivery a i=Trio.date 0 n)
    (s : j<2) (g : launch a i j) :
    Octet.asked a.x (2*n+j) ∧ Octet.bit a.x (2*n+j)=a.bit i := by
  have v := aperture (x:=a.x) (t:=a.tick i) (b:=a.bit i) (range a h i).1 s g
  rw [dated a i e] at v
  exact window v

end Rule30.TrackChime.Sprint
