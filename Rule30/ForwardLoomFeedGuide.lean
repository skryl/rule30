import Rule30.ForwardLoomFeedReady

/-! A packet emitted by a previous physical program enters the
moving register. The lower guide only uses its formation time. -/
namespace Rule30.ForwardLoom.Feed
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite east)
open Switch (State Tape Packet plate guide fuse controller load front coast)

variable {x : Row} {b : State} {d : Nat}

theorem translate (h : Ready x d b) (j : Nat) :
    Switch.Clear (east x j) (atSite (11*j)) d ∧
    Packet (run (east x j) d) (11*j) b := by
  have p : atSite (11*j)=8+143*↑j := by dsimp [atSite,site];omega
  constructor
  · intro s hs i hi
    rw [Toggle.moving,east,h.1 _ hs _ (by omega),Toggle.plain]
    apply same
    omega
  rw [Toggle.moving]
  constructor
  · intro i hi
    rw [east,h.2.1 _ (by dsimp [atSite,site];omega)]
    apply same
    dsimp [atSite,site]
    omega
  rw [Toggle.movingWord,show atSite (11*j)-143*↑j=atSite 0 by dsimp [atSite,site];omega]
  exact h.2.2

def stretch (d : Nat) := (d+899)/900
def distance (l d : Nat) := coast (l+11*stretch d)
def shifts (l d : Nat) := 19*l+206*stretch d

theorem position (w : Tape) (d : Nat) :
    front (distance w.length d) w=11*shifts w.length d := by
  dsimp [front,distance,coast,shifts]
  omega

def cut (l d : Nat) := atSite (11*shifts l d)
def interior (w : Tape) (d u : Nat) (x : Row) :=
  let a := cut w.length d
  fuse (a-↑u) (guide a (controller (distance w.length d) w) u)
    (east x (shifts w.length d))

theorem upper (w : Tape) (d : Nat) :
    Switch.Upper (cut w.length d) (controller (distance w.length d) w) := by
  rw [cut,←position]
  exact Switch.calibrated _ _

variable {u t : Nat}

theorem Ready.drop (h : Ready x u b) (v : t≤u) : Ready (run x t) (u-t) b := by
  constructor
  · intro s hs
    rw [←run_add,show u-t-s=u-(t+s) by omega]
    exact h.1 _ (by omega)
  rw [←run_add,Nat.add_sub_of_le v]
  exact h.2

theorem flow (w : Tape) (d : Nat) (h : Ready x u b) (v : t≤u) :
    run (interior w d u x) t=interior w d (u-t) (run x t) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have g := (translate h (shifts w.length d)).1 t (by omega)
    rw [Toggle.moving,show u-t=u-(t+1)+1 by omega] at g
    rw [run,ih (by omega),show u-t=u-(t+1)+1 by omega]
    rw [interior,(upper w d).join g,interior,←Toggle.moving,←Toggle.moving]
    rfl

theorem meeting (w : Tape) (d : Nat) (h : Ready x u b) :
    let n := distance w.length d
    ∃ y, Packet y (front n w) b ∧ run (interior w d u x) u=load n w y := by
  have a := (translate h (shifts w.length d)).2
  rw [Toggle.moving,←position] at a
  refine ⟨_,a,?_⟩
  rw [flow w d h (by omega),Nat.sub_self,interior,load,cut,←position]
  simp only [guide,Int.natCast_zero,Int.sub_zero]

theorem finish (w : Tape) (d : Nat) (h : Ready x u b) :
    Packet (run (interior w d u x) (u+78*w.length)) (distance w.length d) (w.foldl Switch.act b) := by
  obtain ⟨y,p,e⟩ := meeting w d h
  rw [run_add,e]
  exact Switch.finish p

theorem splice (w : Tape) (u d : Nat) (x : Row) (i : Int) (e : 8+143*↑(shifts w.length d)≤i) :
    Copy.flip (interior w d u x) i=
      interior w d u (Copy.flip x (i-143*↑(shifts w.length d))) := by
  funext j
  simp only [interior,fuse,east,Copy.flip]
  split <;> split <;> (try split) <;> first | rfl | dsimp [cut,atSite,site] at *;omega

end Rule30.ForwardLoom.Feed
