import Rule30.TagRelayOrbit

/-! A one-cell change inside a full return of Holly. The two ordinary
codes for 11 and 01 differ in their support as well as at the head.
Changing just the head suffices. The common steering commands repair
the support, and the remainder of the current turn is a normal return. -/
namespace Rule30.TagRelay.Loop

open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Fir (view)
open Routing.Op (LeftEq)
open Recurrent (frame toggle)
open Ivy.Bud (Stored check)

def pair (b : Bool) : Value := if b then 2 else 6
def head (x : Row) := toggle x 4

private def altered (b : Bool) : Nat := if b then 368 else 96
private def plans (b : Bool) : Two.Feedback.Control.Dense.Steps :=
  if b then
    [(10,"31333"),(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),
     (12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),
     (16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333"),
     (21,"13333"),(23,"13333"),(24,"33331"),(25,"13333"),(23,"1331131"),
     (20,"33313"),(20,"13333"),(22,"13333"),(23,"13333"),(21,"13333")]
  else
    [(12,"33133"),(14,"31333"),(15,"33133"),(16,"13333"),(17,"31333"),
     (19,"13333"),(17,"13333"),(19,"13333"),(20,"13333"),(20,"13333"),
     (22,"13333"),(23,"13333"),(21,"13333"),(23,"13333"),(24,"33331"),
     (25,"13333"),(23,"1331131"),(20,"33313"),(20,"13333"),(22,"13333"),
     (23,"13333"),(21,"13333"),(23,"13333"),(24,"33331"),(25,"13333")]

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private theorem checked (b : Bool) :
    check (length (pair (!b))) (stem (pair (!b))) send (plans b)
      (width (entry (pair b))) (altered b)=true := by cases b <;> decide +kernel

variable {x y : Row} {b : Bool} {f : Map}

theorem one (x : Row) (i : Int) : head x i≠x i ↔ i=4 := Recurrent.toggle_one x 4 i

theorem read (g : Cycle x (pair b) f y) :
    x 4=(!b) ∧ head x 4=b ∧ x 6=true ∧ x 7=false := by
  have a := Packet.cells g
  rw [head,toggle,if_pos rfl,a.1,a.2.1,a.2.2]
  cases b <;> decide

private def western (f : Map) (y : Row) := cold (arm 5752 (tail f y))

private theorem steered (g : Cycle x (pair b) f y) :
    Stored (frame (head x) 25) (western f y) (length (pair (!b))) (stem (pair (!b))) := by
  apply Holly.route (x:=head x) (y:=western f y) outgoing _ (checked b)
  constructor
  · intro i l
    rw [head,toggle,if_neg (by omega)]
    exact g.base _ l
  intro k l
  rw [head,toggle,←g.word _ l]
  have a : ∀q : Bool,∀j : Fin (width (entry (pair q))),
      (altered q).testBit j.val=
        if 0+(↑j.val:Int)=4 then !(data (entry (pair q))).testBit j.val
        else (data (entry (pair q))).testBit j.val := by decide +kernel
  exact a b ⟨k,l⟩

theorem signal (g : Cycle x (pair b) f y) :
    Launched (start (head x)) 5752 (label (pair (!b))) (tail f y) := by
  have h := climbed (y:=arm 5752 (tail f y)) (steered g)
  have e : view (run (frame (head x) 25) 640) (-640)=start (head x) := by
    have eq : frame (head x) 25=view (run (head x) 325) (-150) := by
      funext i
      rw [frame,view]
      congr 1;omega
    funext j
    rw [eq,Fir.view_run,←run_add,start,view,view,view]
    congr 1 <;> omega
  rw [e] at h
  exact ⟨by decide,h⟩

theorem reached (g : Cycle x (pair b) f y) :
    Packet (view (run (head x) 59241) 4752)
      (write (control f) y) (arrive (label (pair (!b)))) := by
  have w := (signal g).receive
  have z := landed (i:=label (pair (!b))) (y:=write (control f) y)
    (x:=port (start (head x)) 5752) ⟨w.1,w.2⟩
  have e : frame (port (start (head x)) 5752) 7=view (run (head x) 59241) 4752 := by
    funext j
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at z

theorem repaired (g : Cycle x (pair b) f y) :
    Packet (run (head x) period) y (f (pair (!b))) := by
  have h := Packet.run (f:=control f) (y:=y) (reached g)
  have e : frame (view (run (head x) 59241) 4752) 792=run (head x) period := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,period]
    congr 1 <;> omega
  rwa [e,Home.control,restored] at h

/-- The changed turn has the same detector column at every tick,
including the register cycle's only candidate missing pulse. -/
theorem same (g : Cycle x (pair b) f y) {t : Nat} (l : t≤period) :
    run (head x) t sensor=run x t sensor := by
  unfold sensor
  by_cases e : t<325
  · apply light_cone
    intro j _ u
    rw [head,toggle,if_neg (by omega)]
  by_cases e' : t≤965
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 13*25≤t by omega)
    rw [resume,resume x]
    exact sameWest (steered g).base (sent (y:=western f y) g).base (by omega)
  by_cases m : t≤59241
  · have z : run (start (head x)) (t-965) (-60)=run (start x) (t-965) (-60) := by
      by_cases u : t-965=326
      · rw [u,(signal g).free.hears (by unfold rail;decide),g.signal.free.hears
          (by unfold rail;decide)]
        cases b <;> decide
      exact (signal g).same g.signal (by omega) u
    rwa [start,start,Fir.view_run,Fir.view_run,←run_add,←run_add,
      show 965+(t-965)=t by omega,view,view,show (-790:Int)+(-60)= -850 by decide] at z
  have a : Packet (view (run x 59241) 4752)
      (write (control f) y) (arrive (label (pair b))) :=
    Flight.read (n:=5752) (f:=f) (y:=y) (x:=x) (i:=pair b) ⟨by decide,g⟩
  have z := behind (operations (control f)) (y:=y) (reached g) a
    (t:=t-59241) (j:= -5602) (by rw [operations.cost];unfold period at l;omega)
      (by rw [operations.cost];decide)
  rwa [Fir.view_run,Fir.view_run,←run_add,←run_add,
    show 59241+(t-59241)=t by omega,view,view,show (4752:Int)+(-5602)= -850 by decide] at z

end Rule30.TagRelay.Loop
