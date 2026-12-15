import Rule30.DoubleRelayWatchBank

/-!
An instruction-boundary reader from the current cells and any
upper bound on the rightmost one, including after an arbitrarily
long residence in the quiet loop. The active phase needs only the
fixed layout, with no external time or support argument.
-/
namespace Rule30.Two.Feedback.Five.Watch.Layout

def find (c : Layout) (x : Row) (m : Nat) :=
  Odometer.first (fun i => x (c.station+1+m-i)) (m+c.ticks c.capacity)
def center (c : Layout) (x : Row) (m d : Nat) : Row :=
  fun j => x (j+(c.station+m-d))

def read (c : Layout) (x : Row) (m : Nat) : Config PC :=
  let d := c.find x m
  let v := c.center x m d
  if m≤d then
    let u := view v c.width (d-m)
    active (OutPort.opening u c.width) (u 0) ((d-m)/c.beat)
  else
    let u := view v c.width (phase c.width (m-d))
    final (OutPort.opening u c.width) (u 0)

def Bounded (c : Layout) (x : Row) (m : Nat) :=
  ∀ j, c.station+1+m<j → x j=false

variable {c : Layout} {a n m d t : Nat} {x : Row} {q : Bool}

theorem located (e : x (c.station+1+m-d)=true)
    (g : ∀ j, c.station+1+m-d<j → x j=false) (l : d≤m+c.ticks c.capacity) :
    c.find x m=d := by
  obtain ⟨_,v,w⟩ := Odometer.first_spec (fun i => x (c.station+1+m-i)) (m+c.ticks c.capacity)
  change x (c.station+1+m-c.find x m)=false → c.find x m=m+c.ticks c.capacity at w
  by_cases f : c.find x m<d
  · have := w (g _ (by omega))
    omega
  by_cases f : d<c.find x m
  · have p : x (c.station+1+m-d)=false := v d f
    rw [e] at p
    contradiction
  omega

theorem readHere (fit : a<2^c.width) (ok : n≤c.capacity) (m : Nat) :
    c.read (c.board a q n) m=active a q n := by
  have loc : c.find (c.board a q n) m=m+c.ticks n := by
    apply located
    · rw [show c.station+1+↑m-↑(m+c.ticks n)=c.head n+1 by unfold head;omega,c.top]
    · intro j hj
      exact c.far a q n _ (by unfold head;omega)
    rw [mul,mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ok) _
  have mid : c.center (c.board a q n) m (m+c.ticks n)=c.raw a q n := by
    funext j;rw [center,board];congr 1;unfold head;omega
  have v := c.waiting a q n
  have law := (localRead _ v).trans (OutPort.subtract (c.armed a q) fit).1
  unfold read
  simp only [loc,mid,if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,law,
    v _ (by unfold band;omega : band c.width≤0),gate]
  rw [mul,Nat.mul_div_cancel_left _ c.positive]

theorem later (c : Layout) (a : Nat) (q : Bool) (t : Nat) (j : Int) :
    run (c.board a q 0) t j=Ruler.frame (c.packet a q) t (j-(c.station+t)) := by
  unfold board
  rw [Recurrent.translate,rawZero,Ruler.frame]
  congr 1;rw [head,zero];omega

theorem last (c : Layout) (a : Nat) (q : Bool) (t : Nat) :
    run (c.board a q 0) t (c.station+1+t)=true := by
  have p : Ruler.frame (c.packet a q) t 1=true := by
    induction t with
    | zero => rw [Ruler.origin];rfl
    | succ t ih =>
      rw [Ruler.add]
      change localRule (Ruler.frame (c.packet a q) t 1) (Ruler.frame (c.packet a q) t 2) (Ruler.frame (c.packet a q) t 3)=true
      rw [ih,blankLater _ _ _ _ _ (by decide),blankLater _ _ _ _ _ (by decide)]
      rfl
  rw [later,show c.station+1+↑t-(c.station+t)=1 by omega,p]

theorem readDone (fit : a<2^c.width) (p : 0<t) (u : t≤m) :
    c.read (run (c.board a q 0) t) m=final a q := by
  have loc : c.find (run (c.board a q 0) t) m=m-t := by
    apply located
    · rw [show c.station+1+↑m-↑(m-t)=c.station+1+t by omega,c.last]
    · intro j hj
      rw [later,blankLater _ _ _ _ _ (by omega)]
    omega
  have mid : c.center (run (c.board a q 0) t) m (m-t)=Ruler.frame (c.packet a q) t := by
    funext j;rw [center,later];congr 1;omega
  have v := c.past a q t
  have law := (localRead _ v).trans (OutPort.subtract (c.armed a q) fit).1
  unfold read
  simp only [loc,mid,if_neg (by omega : ¬m≤m-t),show m-(m-t)=t by omega,law,
    v _ (by unfold band;omega : band c.width≤0),gate]

theorem Live.read {s : Config PC} (h : c.Live s x) (bound : c.Bounded x m) :
    c.read x m=s := by
  cases h with
  | here fit ok => exact readHere fit ok m
  | @done a q t fit enough _ =>
    apply readDone fit (by unfold spend at enough;omega)
    by_cases e : t≤m
    · exact e
    have g := bound _ (by omega : c.station+1+m<c.station+1+t)
    rw [last] at g
    contradiction

theorem Live.unique {s z : Config PC} (h : c.Live s x) (g : c.Live z x) : s=z := by
  have e : ∃ m, c.Bounded x m := by
    cases h with
    | @here a q n _ _ =>
      exact ⟨0,fun j hj => c.far a q n j (by unfold head;omega)⟩
    | @done a q t _ _ _ =>
      refine ⟨t,?_⟩
      intro j hj
      rw [later,blankLater _ _ _ _ _ (by omega)]
  obtain ⟨m,l⟩ := e
  exact (h.read l).symm.trans (g.read l)

end Rule30.Two.Feedback.Five.Watch.Layout
