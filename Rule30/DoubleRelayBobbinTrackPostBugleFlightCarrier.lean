import Rule30.DoubleRelayBobbinTrackPostBugleAlarm

/-! A genuine masked AND is sent an arbitrary number of hops to
a persistent receiver. No condition is placed east of the input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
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
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)

def control (k : Nat) := prepare 0 k (Bugle.tape steady 0)
def Launch (x : Row) (k : Nat) (a b : Bool) :=
  Mask.Pin (Post.source x k) (control k) a b

def marker (x : Row) (t : Nat) :=
  run x t (-884)=true ∧ run x (t+64360) (-884)=true ∧ run x (t+64361) (-884)=true

def report (dense : Bool) (x : Row) (t : Nat) :=
  marker x t ∧ found true dense x (t+191329)

variable {x y : Row} {k t : Nat} {a b : Bool}

theorem receipt (g : Launch x k a b) (l : 0<k) :
    gate (run x (64360*k)) (Bugle.tape steady 0) (a && b) := by
  cases k with
  | zero => omega
  | succ k =>
    have h : Port (move 0 (Post.source x (k+1))) (control k) (a && b) := Mask.first g
    have z := ship (k:=k) (y:=Bugle.tape steady 0) h
    have e : trip 0 (move 0 (Post.source x (k+1))) k=view (run x (64360*(k+1))) 160 := by
      funext j
      rw [trip,move,Post.source,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,←run_add,
        view,view,view,view,show Courier.period 0=64360 from rfl]
      congr 1;omega
      omega
    rwa [e] at z

theorem bit (g : Launch x k a b) (l : 0<k) (n : Nat) :
    run x (64360*k+138628*n) 164=(a && b) := by
  have h := site (execute (receipt g l) n)
  have u : state steady (a && b) n=(a && b) := held _ _ _
  rw [steadyTime,u] at h
  rw [run_add]
  exact h

theorem mobile (g : Launch x k a b) : Cue.Rides (Cue.other x k) k (a && b) := by
  have same (j : Int) (p : 0≤j) :
      Post.source (Cue.other x k) k j=Post.source x k j := by
    rw [Post.source,view,Cue.other,if_neg (by omega),Post.source,view]
  refine ⟨a,b,rfl,?_,(same _ (by decide)).trans g.one,(same _ (by decide)).trans g.two,
    (same _ (by decide)).trans g.tag,(same _ (by decide)).trans g.four,
    (same _ (by decide)).trans g.bit⟩
  intro j p
  rw [Post.source,view,Cue.other,if_pos (by omega)]
  congr 1;omega

theorem common (g : Launch x k a b) (j : Int) (l : 160-↑(64360*k:Nat)≤j) :
    Cue.other x k j=x j := by
  rw [Cue.other]
  split
  next u =>
    have z := g.left (j-(160+↑k)) (by omega)
    rw [Post.source,view,show (160:Int)+↑k+(j-(160+↑k))=j by omega] at z
    rw [z,control,Courier.control,if_pos (by omega)]
    apply Courier.stable _ _ _ _ (by omega)
    · rw [show Courier.period 0=64360 from rfl]
      omega
    rw [show Courier.period 0=64360 from rfl]
    omega
  rfl

theorem tooEarly (g : Launch x k a b) (h : t+138146≤64360*k) : ¬marker x t := by
  have z := Cue.uniform (mobile g) (t:=t) (by omega)
  have eq (s : Nat) (l : s≤t+128720) :
      run (Cue.other x k) s (-884)=run x s (-884) :=
    light_cone fun _ p _ => common g _ (by omega)
  rintro ⟨p,q,r⟩
  rw [Cue.quiet,eq _ (by omega),eq _ (by omega),eq _ (by omega),r,p,q,localRule] at z
  simp at z

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
