import Rule30.WatchHeadCanalLaneContact

/-! The western preparation uses only the common upper continuation.
All installations carry the same bare upper word. The single variable
cell is a distance twice the launch delay to its east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Packet

def distance (m n : Nat) := T m+13+n
def station (m n : Nat) := site (distance m n)
def root (m n : Nat) := station m n+13-↑(T m)
def bit (m n : Nat) := input (root m n) m
def sky (r : Int) : Row := fun i => body 0 seed (i-r).toNat

def setup (m n : Nat) := Latch.fit (sky (root m n)) (T m) (station m n+12)
  (lay (station m n) 0 0x800)

def board (m n : Nat) (b : Bool) :=
  if b then setup m n else miss (setup m n) (root m n) m

variable (m n : Nat)

theorem surface : High (setup m n) (root m n) 0 seed := by
  intro i
  have b := (Latch.fitted (sky (root m n)) (T m) (station m n+12)
    (lay (station m n) 0 0x800)).2 0 (by omega) (root m n+↑i) (by unfold root;omega)
  change setup m n (root m n+↑i)=sky (root m n) (root m n+↑i) at b
  rw [b,sky,show (root m n+↑i-root m n).toNat=i by omega]

private theorem fixed (i : Int) (l : i≤station m n+12) :
    run (setup m n) (T m) i=lay (station m n) 0 0x800 i := by
  rw [setup,(Latch.fitted _ _ _ _).1]
  exact if_pos l

theorem calibrated (b : Bool) (i : Int) (l : i≤station m n+12) :
    run (board m n b) (T m) i=lay (station m n) 0 0x800 i := by
  cases b
  · rw [board,if_neg (by decide),earlier _ _ (by unfold input root;omega)]
    exact fixed m n i l
  exact fixed m n i l

theorem active (b : Bool) : Lower (run (board m n b) (T m)) (station m n) 0 := by
  intro i
  rw [calibrated m n b _ (by omega),lower]

theorem landing (b : Bool) :
    Gate (run (board m n b) (T m)) (station m n) (if b then 0xa23 else 0xa3e) := by
  refine ⟨active m n b,?_,?_⟩
  · intro i hi
    rw [calibrated m n b _ (by omega),upper]
  rw [show station m n+13=root m n+↑(T m) by unfold root;omega]
  cases b
  · exact dim (surface m n) m
  exact bright (surface m n) m

theorem rear (b : Bool) :
    Lower (run (board m n b) (T m)) (Latch.origin (T m) n) 8 := by
  have l := (active m n b).west.west.west.west.west.west.west.west
  rw [show station m n-41-41-41-41-41-41-41-41=Latch.origin (T m) n by
    unfold station distance Latch.origin Latch.distance site;omega] at l
  exact l

theorem bottom (b : Bool) : Lower (board m n b) (site n) 0 := Latch.initial (rear m n b)

theorem singleton (b : Bool) : board m n b=trial (setup m n) (bit m n) b := by
  cases b
  · rfl
  have h : setup m n (bit m n)=true := (endpoints (surface m n) m).1
  funext i
  rw [board,if_pos rfl,trial]
  split
  · rename_i e;exact e.symm ▸ h
  rfl

theorem exactBit (b : Bool) : board m n b (bit m n)=b := by rw [singleton,trial,if_pos rfl]

theorem pinned (i : Int) (l : i≠bit m n) : board m n true i=board m n false i := by
  rw [singleton,singleton,trial,trial,if_neg l,if_neg l]

theorem together (t : Nat) (l : t<T m) (i : Int) (q : i≤root m n+↑t+1) :
    run (board m n false) t i=run (board m n true) t i :=
  shared m t l i q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
