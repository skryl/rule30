import Rule30.TransitFetchCarrier

/-!
Restart the description at any later tick on the same left-moving
line. The portion of the firing sequence ahead of that point is
exactly the unused suffix of the original specification.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)
open Spool (wire)

def launch (x : Row) (d : Nat) : Row := fun j => frame x d (j-2*↑d)

variable {x : Row} {u : Nat → Bool} {k d : Nat}

theorem later (x : Row) (d t : Nat) (j : Int) :
    frame (launch x d) t j=frame x (d+t) (j-2*↑d) := by
  induction t generalizing j with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    rw [←Nat.add_assoc,HeadPilot.tick,HeadPilot.tick x,ih,ih,ih]
    congr 2 <;> omega

theorem launch.source (x : Row) (d : Nat) :
    launch x d (-2)=lane x d 0 := by simp [lane,atRay,launch,wire]

theorem launch.slot (x : Row) (d i : Nat) :
    Fetch.slot (launch x d) i=Fetch.slot x (2*d+i) := by
  rw [Fetch.slot,later,Fetch.slot,show d+i/2=(2*d+i)/2 by omega,
    show cell i-2*↑d=cell (2*d+i) by unfold cell;omega]

theorem Ready.shift (h : Ready x u k) (d : Nat) :
    Ready (launch x d) (fun i => u (2*d+i)) (k-2*d) := by
  intro i l
  rw [launch.slot,h _ (by omega)]

theorem Ready.split (h : Ready x u k) {n : Nat} (b : 2*d+n≤k)
    {v : Nat → Bool} (g : ∀ i<n, u (2*d+i)=v i) : Ready (launch x d) v n := by
  intro i l
  exact ((h.shift d) i (by omega)).trans (g i l)

end Rule30.Transit.Fetch
