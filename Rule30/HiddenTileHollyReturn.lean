import Rule30.HiddenTileHollyInstall

/-! The launch and receipt of three independent digits use the
same physical register. Changing the length of the eastward leg
can put the next eight-state packet at any desired later site. -/
namespace Rule30.HiddenTile.Holly.Home
open Recurrent (frame frame_add)
open Fir (view)
open Ivy.Bud (Stored)

def control (f : Map) : Map := fun i => f (revert i)
def tail (f : Map) (y : Row) := batch land (write (control f) y)
def issue (n : Nat) (f : Map) (y : Row) := Launch (arm n (tail f y))
def turn (f : Map) (y : Row) := issue 5752 f y
def period : Nat := 69537
def Flight (x : Row) (n : Nat) (i : Value) (f : Map) (y : Row) :=
  40≤n ∧ Packet x (issue n f y) i

variable {x y : Row} {i : Value} {f : Map} {n : Nat}

theorem Flight.launching (g : Flight x n i f y) :
    Launched (start x) n (label i) (tail f y) := by
  obtain ⟨h,z⟩ := launch (y:=arm n (tail f y)) g.2
  exact ⟨g.1,h,z⟩

theorem Flight.received (g : Flight x n i f y) :
    Packet (frame (port (start x) n) 7) (write (control f) y) (arrive (label i)) :=
  landed ⟨g.launching.receive.1,g.launching.receive.2⟩

theorem Flight.read (g : Flight x n i f y) :
    let r := view (run x (1721+10*n)) (↑n-1000)
    Packet r (write (control f) y) (arrive (label i)) := by
  have e : frame (port (start x) n) 7=view (run x (1721+10*n)) (↑n-1000) := by
    funext j
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rw [←e]
  exact g.received

theorem Flight.output (g : Flight x n i f y) :
    Packet (view (run x (12017+10*n)) (↑n-5752)) y (f i) := by
  have p := Packet.run (f:=control f) (y:=y) g.read
  have e : frame (view (run x (1721+10*n)) (↑n-1000)) 792=
      view (run x (12017+10*n)) (↑n-5752) := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [e,control,restored] at p
  exact p

theorem returned (g : Packet x (turn f y) i) : Packet (run x period) y (f i) := by
  have p : Flight x 5752 i f y := ⟨by decide,g⟩
  have e := p.output
  have h : view (run x (12017+10*5752)) (↑(5752:Nat)-5752)=run x period := by
    funext j
    rw [view,show (↑(5752:Nat):Int)-5752+j=j by omega]
    rfl
  rwa [h] at e

theorem stationary (f : Map) (y : Row) (i : Value) :
    let x := pack (turn f y) i
    (x 4=i.val.testBit 2 ∧ x 6=i.val.testBit 1 ∧ x 7=i.val.testBit 0) ∧
    (run x 69537 4=(f i).val.testBit 2 ∧ run x 69537 6=(f i).val.testBit 1 ∧
     run x 69537 7=(f i).val.testBit 0) ∧ ∀j,j<0 → run x 69537 j=y j := by
  have p := Holly.packed (turn f y) i
  have h := returned (f:=f) (y:=y) p
  exact ⟨p.cells,h.cells,h.base⟩

end Rule30.HiddenTile.Holly.Home
