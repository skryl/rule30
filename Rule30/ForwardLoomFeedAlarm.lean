import Rule30.ForwardLoomFeedGuide

/-! The western alarm waits for the generated packet, every
operation, and a clear corridor. Its timing is uniform over every
register state and upper continuation. -/
namespace Rule30.ForwardLoom.Feed
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite east)
open Switch (State Tape Packet load front coast)

def deadline (l d u : Nat) := u+78*l+26*distance l d
def board (w : Tape) (d u : Nat) (x : Row) :=
  Toggle.join (interior w d u x) (deadline w.length d u)

variable {x : Row} {b : State} {d u t : Nat}

theorem travel (w : Tape) (d : Nat) (h : Ready x u b) :
    Packet (run (interior w d u x) (deadline w.length d u)) 0 (w.foldl Switch.act b) ∧
    ∀ s<26*distance w.length d,
      Toggle.Clear (run (interior w d u x) (u+78*w.length+s)) (26*distance w.length d-s) := by
  have z := finish w d h
  rw [show distance w.length d=2*(103*(w.length+11*stretch d)) by
    dsimp [distance,coast];omega] at z
  have p := z.walk
  rw [←run_add,show 52*(103*(w.length+11*stretch d))=26*distance w.length d by
    dsimp [distance,coast];omega] at p
  exact ⟨p.1,fun s hs => by rw [run_add _ (u+78*w.length)];exact p.2 s hs⟩

theorem clear (w : Tape) (v : u≤d) (h : Ready x u b)
    (s : Nat) (hs : s<deadline w.length d u) :
    Toggle.Clear (run (interior w d u x) s) (deadline w.length d u-s) := by
  by_cases f : s<u+78*w.length
  · intro i hi
    have p := (finish w d h).1
    rw [show u+78*w.length=s+(u+78*w.length-s) by omega,run_add] at p
    rw [Back.past p i (by dsimp [distance,atSite,site,coast,stretch];omega),Toggle.plain]
    apply same
    dsimp [atSite,site,deadline,distance,coast]
    omega
  have z := (travel w d h).2 (s-(u+78*w.length)) (by dsimp [deadline] at hs;omega)
  rw [show u+78*w.length+(s-(u+78*w.length))=s by omega,
    show 26*distance w.length d-(s-(u+78*w.length))=deadline w.length d u-s by
      dsimp [deadline];omega] at z
  exact z

theorem schedule (w : Tape) (v : u≤d) (h : Ready x u b) :
    (w.foldl Switch.act b=.first → first (board w d u x) (deadline w.length d u+16)) ∧
    (w.foldl Switch.act b≠.first → ¬rings (board w d u x)) := by
  have a := (travel w d h).1.receive
  have p := clear w v h
  constructor
  · intro e
    apply first.shift _ (Toggle.deliver p).2
    rw [(Toggle.deliver p).1]
    exact a.1 e
  exact fun e => Toggle.delivered p (a.2 e)

theorem exact (w : Tape) (v : u≤d) (h : Ready x u b) :
    Prefix.alarm.eventually (board w d u x) ↔ w.foldl Switch.act b=.first := by
  rw [Prefix.hears]
  have p := schedule w v h
  by_cases e : w.foldl Switch.act b=.first
  · exact iff_of_true (p.1 e).rings e
  exact iff_of_false (p.2 e) e

theorem during (w : Tape) (v : u≤d) (h : Ready x u b) (e : t≤u) :
    run (board w d u x) t=board w d (u-t) (run x t) := by
  have y : t≤deadline w.length d u := by dsimp [deadline];omega
  rw [board,Toggle.countdown y (fun j hj => clear w v h j (by omega)),flow w d h e,
    show deadline w.length d u-t=deadline w.length d (u-t) by dsimp [deadline];omega]
  rfl

theorem edited (w : Tape) (v : u≤d) (h : Ready x u b) (e : t≤u) (i : Int) (a : 8≤i) :
    Copy.flip (run (board w d u x) t) (i+143*↑(shifts w.length d))=
      board w d (u-t) (Copy.flip (run x t) i) := by
  rw [during w v h e,board,board]
  have f (y : Row) (D : Nat) : Copy.flip (Toggle.join y D) (i+143*↑(shifts w.length d))=
      Toggle.join (Copy.flip y (i+143*↑(shifts w.length d))) D := by
    funext j
    simp only [Copy.flip,Toggle.join]
    split <;> split <;> first | rfl | dsimp [Toggle.ray] at *;omega
  rw [f,splice _ _ _ _ _ (by omega),Int.add_sub_cancel]

end Rule30.ForwardLoom.Feed
