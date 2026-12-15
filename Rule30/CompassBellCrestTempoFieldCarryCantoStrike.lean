import Rule30.CompassBellCrestTempoFieldCarryCantoCold

/-! The only diagnostic changes are at −8720 after the selector reading and −8722 after the next tick's operand reading. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


def after (x : Row) (i : Int) (e : Bool) := if e then Mast.flip x i else x
def firstRow (r : Nat → Row) (u : Nat) (e : Bool) :=
  Rule30.step (after (r u) (-8720) e)
def restart (r : Nat → Row) (u : Nat) (e f : Bool) :=
  after (firstRow r u e) (-8722) f
def trial (r : Nat → Row) (u : Nat) (e f : Bool) (t : Nat) :=
  if t≤u then r t else if t=u+1 then firstRow r u e else
    run (restart r u e f) (t-(u+1))
def cut (r : Nat → Row) (u : Nat) (e : Bool) := trial r u e (!e)
def day (n k : Nat) := Alto.stamp n (3*k+1)
def clock (n t : Nat) := Alto.phase (t-Recur.anchor n)

variable {r : Nat → Row} {n t u k : Nat} {s : Bool}

theorem date (n k : Nat) : day n k=origin n+14*k+5 := by unfold day Alto.stamp;omega
theorem rises (n k : Nat) : origin n≤day n k := by rw [date];omega
theorem startPhase (n k : Nat) : clock n (day n k)=3 := by
  rw [date];unfold clock Alto.phase origin Alto.window period;omega

theorem armed (h : Alto.Covered r n s) (l : origin n≤t) :
    Mast.State s (view (r t) (-8722)) (clock n t) := by
  have p : Recur.anchor n+90≤t := by unfold origin Alto.window period at l;omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show Recur.anchor n≤t by omega)
  rw [clock,h.2.2,←Fir.view_run,Nat.add_sub_cancel_left]
  exact h.2.1.steady (by omega)

theorem hot (h : Alto.Covered r n true) (k : Nat) :
    Mast.State true (view (r (day n k)) (-8722)) 3 := by
  rw [←startPhase n k]
  exact armed h (rises n k)

theorem align (x : Row) (i : Nat) (e : Bool) :
    view (after x (-8722+↑i) e) (-8722)=press (view x (-8722)) i e := by
  funext j
  cases e <;> simp [view,after,press,Mast.flip]

theorem restartAt (r : Nat → Row) (u : Nat) (e f : Bool) :
    view (restart r u e f) (-8722)=rest (view (r u) (-8722)) e f := by
  refine (align (firstRow r u e) 0 f).trans ?_
  rw [rest]
  apply congrArg (fun y => press y 0 f)
  have eq := align (r u) 2 e
  rw [firstRow,show (-8720:Int)= -8722+↑(2:Nat) by omega]
  change view (run _ 1) _=_
  rw [←Fir.view_run]
  exact congrArg Rule30.step eq

theorem past (r : Nat → Row) (u : Nat) (e f : Bool) (l : 1≤t) :
    view (trial r u e f (u+1+t)) (-8722)=run (rest (view (r u) (-8722)) e f) t := by
  rw [trial,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,←Fir.view_run,restartAt]

theorem quiet (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : day n k+4≤t) :
    Holds (view (cut r (day n k) e t) (-8722)) (clock n t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show day n k+1≤t by omega)
  rw [cut,past _ _ _ _ (by omega),
      show clock n (day n k+1+i)=phase i by
        have a := startPhase n k
        have b := rises n k
        unfold clock Alto.phase phase origin at *;omega]
  exact holds (hot h k) e (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
