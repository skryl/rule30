import Rule30.GridRevisitClockRailAnchor

/-!
At an aligned stationary site the first low of the travelling front
is also the first occurrence of the complete detector word. Only
the initial geometry is constrained. The detector scans every tick.
-/
namespace Rule30.Grid.Revisit.ClockRail
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

def Fits (i : Nat) (b : Bool) (k : Nat) := date i b k<713*k
def home (n i : Nat) (b : Bool) (k : Nat) := n+713*k-1-date i b k

variable {x : Tape} {n i t k u : Nat} {b : Bool}

theorem behind (a : Fits i b k) (l : t≤date i b k)
    (c : 537≤u ∨ t+1530≤date i b k) :
    t≤date i b ((home n i b k+t+u-n)/713) := by
  unfold home
  unfold Fits at a
  cases b <;> simp only [date,speed,Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem Post.peek (h : Post x n i b) (a : Fits i b k) (l : t≤date i b k)
    (c : 537≤u ∨ t+1530≤date i b k) :
    steps x t (home n i b k+t+u)=
      (slab t).testBit ((home n i b k+t+u-n)%713) := by
  let v := home n i b k+t+u-n
  have e : home n i b k+t+u=n+713*(v/713)+v%713 := by
    unfold v home
    unfold Fits at a
    omega
  have z := h.word (behind (n:=n) a l c) (v%713) (by omega)
  rwa [←e] at z

theorem Post.before (h : Post x n i b) (a : Fits i b k) (l : t<date i b k) :
    ¬Mark (steps x t) (home n i b k+t) := by
  intro e
  let r := home n i b k+t-n
  have p : n≤home n i b k+t := by unfold home;unfold Fits at a;omega
  have y (u : Nat) (w : u<557) (c : 537≤u ∨ t+1530≤date i b k) :
      (slab t).testBit ((r+u)%713)=face u := by
    rw [show r+u=home n i b k+t+u-n by unfold r;omega,←h.peek a (by omega) c]
    exact e _ w
  by_cases s : t+1530≤date i b k
  · exact miss (t:=t) (r:=r) (fun u w => y u w (Or.inr s))
  have z := anchor (t:=t) (r:=(r+537)%713) (by omega) (by
    intro j d
    rw [show ((r+537)%713+j)%713=(r+(536+j+1))%713 by omega,
      y _ (by omega) (Or.inl (by omega)),face])
  have q : date i b k%15=0 := by rw [show_date];omega
  have u : r+date i b k+1=713*k+t := by unfold r home;unfold Fits at a;omega
  omega

theorem Post.arrive (h : Post x n i b) (a : Fits i b k) :
    Mark (steps x (date i b k)) (home n i b k+date i b k) := by
  rw [show home n i b k+date i b k=n+713*k-1 by unfold home;unfold Fits at a;omega]
  intro u l
  cases u with
  | zero => rw [Nat.add_zero,face];exact h.low k
  | succ u =>
    rw [show n+713*k-1+(u+1)=n+713*k+u by have := h.1;omega,face,
      h.word (Nat.le_refl _) _ (by omega),←phase,show date i b k%15=0 by rw [show_date];omega]
    rfl

end Rule30.Grid.Revisit.ClockRail
