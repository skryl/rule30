import Rule30.TransitWakeExample
import Rule30.TransitInstruction
import Rule30.WatchHeadRelaySchedule

/-!
The receiver occupies rays −1 and −2, immediately west of the program.
A protected bit of the incoming word crosses ray 0 at a contact.
Its predecessor is low and successor high. Moving the prepared phase
by one tap period toggles just one entry of the receiver truth table.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)
open Carrier (ray)
open Counter (one tap)
open HeadRelay (capacity slot delay)
open Instruction (decode)

def start (m : Nat) := Wake.cost (2^capacity m)+2^capacity m+1
def base (m : Nat) : Int := tap (slot m 0)
def page (m p : Nat) : Row := fun j => ray one (start m+p) (j+base m)
def time (m i : Nat) := delay m i+1
def jump (m i : Nat) := 2^slot m i
def op (m p i : Nat) := decode (page m p) (-2) (time m i)

variable {m i l : Nat}

theorem cross (m p t : Nat) (j : Int) :
    frame (page m p) t j=ray one (start m+p+t) (j+base m+2*↑t) := by
  rw [Carrier.add]
  induction t generalizing j with
  | zero => simp [Ruler.origin,page,ray,run]
  | succ t ih =>
    have next (x : Row) : frame x (t+1) j=
        localRule (frame x t j) (frame x t (j+1)) (frame x t (j+2)) := by
      rw [frame,run,step,frame,frame,frame]
      congr 2 <;> omega
    rw [next,ih,ih,ih,Carrier.advance]
    congr 2 <;> omega

theorem ready (a : i<m) (p : Nat) :
    Wake.Armed (ray one (start m+p)) (jump m i) (tap (slot m i)) := by
  rw [← Wake.counter]
  have l := Nat.le_of_lt (HeadRelay.selected a).1
  have h := Wake.cost.mono l
  have u := Nat.pow_le_pow_right (by decide : 0<2) l
  exact Wake.armed Center.single (by unfold start;omega)

theorem assigned (a : i<m) :
    base m+2*↑(delay m i)=(tap (slot m i):Int) := by
  have h := (HeadRelay.mark a).1
  unfold base
  omega

theorem port (a : i<m) (p : Nat) :
    frame (page m p) (delay m i) (-1)=false ∧
    frame (page m p) (delay m i) 1=true := by
  have g := (ready a p).later (delay m i)
  rw [cross,cross,Carrier.add,
    show -1+base m+2*↑(delay m i)=(tap (slot m i):Int)-1 by have := assigned a;omega,
    show 1+base m+2*↑(delay m i)=(tap (slot m i):Int)+1 by have := assigned a;omega]
  exact ⟨by simpa [Wake.start] using g.guard 0,g.high⟩

theorem choice (a : i<m) (p : Nat) :
    frame (page m (p+jump m i)) (delay m i) 0=
      !frame (page m p) (delay m i) 0 := by
  rw [cross,cross,Int.zero_add,assigned a,
    show start m+(p+jump m i)+delay m i=start m+p+(delay m i+jump m i) by omega,
    Carrier.add,Carrier.add one (start m+p) (delay m i),(ready a p).flip]

theorem earlier (a : i<m) (p : Nat) (j : Int) (l : j<2*↑(delay m i)) :
    page m (p+jump m i) j=page m p j := by
  rw [page,page,←Nat.add_assoc,Carrier.add]
  exact (ready a p).before _ (by have := assigned a; omega)

end Rule30.Transit.Spool
