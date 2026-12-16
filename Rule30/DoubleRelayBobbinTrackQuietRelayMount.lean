import Rule30.DoubleRelayBobbinTrackQuietRelayWindow

/-! Strict-past installation. Neither the command at the opening
nor any bit above it at the opening enters the western preparation.
The target is the same waiting plate for every source. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
open Quick.Seven.Library.Steer
set_option Elab.async false

structure Pair (x : Row) (a : Int) (d : Nat) (b : Bool) : Prop where
  room : 4≤d
  bit : x a=b
  gap : ∀j,a<j → j<a+↑d → x j=false
  mark : x (a+↑d)=true
  next : x (a+↑d+1)=true

variable (d n i : Nat) (x : Row)

def site := ray d n i+pad d
def origin := site d n i-↑(2*i:Nat)
def pins (s : Fin (2*i)) :=
  let j := origin d n i+↑s.val
  (run x s.val j,run x s.val (j+1))

def lower := Dock.west (2*i) (pins d n i x) (site d n i-1) (wall d n i)
def install : Row := fun j => if j<origin d n i then lower d n i x j else x j
def landing : Row := fun j => if j<site d n i then wall d n i j else run x (2*i) j

theorem common (y : Row) (e : pins d n i x=pins d n i y) :
    ∀j<origin d n i,install d n i x j=install d n i y j := by
  intro j l
  rw [install,install,if_pos l,if_pos l,lower,lower,e]

theorem upper (s : Nat) (j : Int) (l : origin d n i+↑s≤j) :
    run (install d n i x) s j=run x s j :=
  light_cone (fun p e _ => if_neg (by omega))

theorem restore : run (install d n i x) (2*i)=landing d n i x := by
  let p := site d n i-1
  let y := Back.repair x (2*i) p (landing d n i x)
  have u : ∀j>p,landing d n i x j=run x (2*i) j := fun j l => if_neg (by unfold p at l;omega)
  obtain ⟨f,g⟩ := Back.restore u
  have h : install d n i x=y := by
    funext j
    rw [install]
    split
    next l =>
      apply Dock.solve
      · intro r k
        change _=run (Back.repair x (2*i) p (landing d n i x)) (2*i) r
        rw [f,landing,if_pos (by omega)]
      · intro s
        dsimp only [pins,origin,Int.sub_add_cancel]
        rw [show site d n i-1+1=site d n i by omega]
        exact Prod.ext (g s.val (by omega) _ (by unfold p;omega)).symm
          (g s.val (by omega) _ (by unfold p;omega)).symm
      unfold origin at l
      omega
    next l =>
      exact (g 0 (by omega) _ (by unfold origin at l;unfold p;omega)).symm
  rw [h]
  exact f

variable {d n i : Nat} {x : Row} {b : Bool}

theorem Pair.start (h : Pair (run x (2*i)) (site d n i) d b) :
    Head (run (install d n i x) (2*i)) (ray d n i) d b := by
  rw [restore]
  have p : 0<pad d := by unfold pad;split <;> omega
  have q := h.room
  have u (j : Int) (a : site d n i≤j) : landing d n i x j=run x (2*i) j :=
    if_neg (by omega)
  refine ⟨q,?_,?_,?_,?_,?_,?_⟩
  · rw [landing,if_pos (by unfold site;omega)]
    simpa using fixed d n i 0 (by decide)
  · intro g
    rw [landing,if_pos (by unfold site pad;rw [if_neg g];omega),fixed _ _ _ _ (by decide),
      decide_eq_false (by decide)]
  · rw [u _ (by unfold site;omega)]
    exact h.bit
  · intro j l r
    rw [u _ (by unfold site;omega)]
    exact h.gap _ l r
  · rw [u _ (by unfold site;omega)]
    exact h.mark
  rw [u _ (by unfold site;omega)]
  exact h.next

theorem Pair.west (j : Int) (l : j<0) :
    run (install d n i x) (2*i) (ray d n i+j)=wall d n i (ray d n i+j) := by
  rw [restore,landing,if_pos (by unfold site pad;split <;> omega)]

theorem Pair.window (h : Pair (run x (2*i)) (site d n i) d b) :
    Window (run (install d n i x) (2*i)) d n i (accept d b) := h.start.window Pair.west

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
