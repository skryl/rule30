import Rule30.DoubleRelayBobbinTrackPostTocsinContact

/-! An arbitrary infinite sequence of waits and unary updates.
All visits take place on one orbit. The two initializations
differ only at the physical gate bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800

abbrev Plan := Nat → Order

def prefixRow (p : Plan) (j : Nat) : Nat → Row → Row
  | 0,y => y
  | n+1,y => lay (p j) (prefixRow p (j+1) n y)

def tape (p : Plan) (j : Nat) : Row := fun i =>
  if i<0 then prefixRow p j (-i).toNat (fun _ => false) i else false

def init (p : Plan) (b : Bool) : Row :=
  view (Courier.initial (tape p 0) b (fun _ => false)) (-162)

def time (p : Plan) : Nat → Nat
  | 0 => 0
  | n+1 => time p n+duration (p n)

def state (p : Plan) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => update (p n).invert (state p b n)

variable {x y : Row} {p : Plan} {b v : Bool} {n : Nat}

theorem stable (p : Plan) (j m n : Nat) (x y : Row) (i : Int)
    (r : i<0) (l : -i≤↑m) (u : -i≤↑n) :
    prefixRow p j m x i=prefixRow p j n y i := by
  induction m generalizing j n i with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [prefixRow,prefixRow]
      apply support (p j) r
      intro z a f
      unfold duration at a
      exact ih _ _ z f (by omega) (by omega)

theorem stencil (p : Plan) (j n : Nat) (y : Row) (i : Int) (r : i<0) (l : -i≤↑n) :
    tape p j i=prefixRow p j n y i := by
  rw [tape,if_pos r]
  exact stable _ _ _ _ _ _ i r (by omega) l

theorem installed (p : Plan) (j : Nat) : LeftEq (tape p j) (lay (p j) (tape p (j+1))) := by
  intro i r
  rw [stencil p j ((-i).toNat+1) (fun _ => false) i r (by omega),prefixRow]
  apply support (p j) r
  intro z a f
  unfold duration at a
  exact (stencil p (j+1) _ _ z f (by omega)).symm

theorem first (p : Plan) (b : Bool) : gate (init p b) (tape p 0) b := by
  have e : view (init p b) 162=Courier.initial (tape p 0) b (fun _ => false) := by
    funext j
    rw [init,view,view,show (-162:Int)+(162+j)=j by omega]
  rw [gate,e]
  exact startup _ _ _

theorem one (p : Plan) (i : Int) : init p false i≠init p true i ↔ i=166 := by
  rw [init,init,view,view,Courier.only]
  omega

theorem send (h : gate x (tape p n) v) :
    gate x (lay (p n) (tape p (n+1))) v :=
  ⟨h.1.trans (installed p n),h.2⟩

theorem execute (g : gate x (tape p 0) b) (n : Nat) :
    gate (run x (time p n)) (tape p n) (state p b n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [time,run_add,state]
    exact visit (send ih)

theorem actual (p : Plan) (b : Bool) (n : Nat) :
    run (init p b) (time p n) 166=state p b n :=
  site (execute (first p b) n)

theorem localUpdate (g : gate x (tape p n) v) :
    run x (duration (p n)) 166=update (p n).invert (x 166) := by
  rw [site g]
  exact site (visit (send g))

theorem increasing (p : Plan) (n : Nat) : time p n+250848≤time p (n+1) := by
  rw [time,duration]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
