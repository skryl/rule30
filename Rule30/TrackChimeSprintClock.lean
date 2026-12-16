import Rule30.TrackChimeSprintHop

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! Both regular widths use exactly 35 × 2²² ticks. The two end
variants also pay the fixed latency of an Octet contact. -/

def Q := 146800640
def D := 64033661

def far : Hop :=
  ⟨206,9147488,List.replicate 19 0 ++ [1,0,0,2,0,2,1],
   by decide,by decide,by decide +kernel⟩

def near : Hop :=
  ⟨16447,9149808,List.replicate 11 0 ++ [8,6,1],
   by decide,by decide,by decide +kernel⟩

def end0 : Hop :=
  ⟨35255,9152495,[11],by decide,by decide,by decide +kernel⟩

def end1 : Hop :=
  ⟨109742,9163136,[0,0,0,0,1,0,0,8,1],by decide,by decide,by decide +kernel⟩

def exampleHop : Hop :=
  ⟨148,8010,[12],by decide,by decide,by decide +kernel⟩

def finish (j : Nat) := if j=0 then end0 else end1

theorem geometry :
    ticks far=Q ∧ width far=D ∧ ticks near=Q ∧ width near=D-1 ∧
    ticks exampleHop=151628 ∧ width exampleHop=57373 := by decide +kernel

theorem endTime {j : Nat} (l : j<2) :
    ticks (finish j)=Q+1048576*j+13732 ∧ width (finish j)=D := by
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide +kernel

def prepare (h : Hop) : Nat → Row → Row
  | 0,y => y
  | n+1,y => load h (prepare h n y)

def trip (h : Hop) (x : Row) (n : Nat) :=
  view (run x (ticks h*n)) (-↑(width h*n:Nat))

variable {x y : Row} {b : Bool} {n : Nat}

theorem ship (h : Hop) (g : Courier.Port x (prepare h n y) b) :
    Courier.Port (trip h x n) y b := by
  induction n generalizing x with
  | zero =>
    rw [show trip h x 0=x by funext i;rw [trip,view];simp [run]]
    exact g
  | succ n ih =>
    have e : trip h x (n+1)=trip h (move h x) n := by
      funext i
      rw [trip,Nat.mul_succ,Nat.mul_succ,Nat.add_comm (ticks h*n),
        trip,move,Fir.view_run,←run_add,view,view,view]
      congr 1;omega
    rw [e]
    exact ih (send h g)

theorem stable (h : Hop) (m n : Nat) (i : Int) (l : i<0)
    (a : -i≤↑((ticks h+width h)*m:Nat)) (b : -i≤↑((ticks h+width h)*n:Nat)) :
    prepare h m x i=prepare h n y i := by
  induction m generalizing n i with
  | zero => simp at a;omega
  | succ m ih =>
    cases n with
    | zero => simp at b;omega
    | succ n =>
      rw [prepare,prepare]
      rw [Nat.mul_succ] at a b
      apply same _ l
      intro j u p
      exact ih _ _ p (by omega) (by omega)

theorem travel {t : Nat} {r : Int} (h : Hop)
    (g : Courier.Port (view (run x t) r) (prepare h n y) b) :
    Courier.Port (view (run x (t+ticks h*n)) (r-↑(width h*n:Nat))) y b := by
  have v := ship h g
  have e : trip h (view (run x t) r) n=
      view (run x (t+ticks h*n)) (r-↑(width h*n:Nat)) := by
    funext i
    rw [trip,Fir.view_run,←run_add,view,view,view]
    congr 1;omega
  rwa [e] at v

end Rule30.TrackChime.Sprint
