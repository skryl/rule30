import Rule30.DoubleRelayWatchColumnSim

/-!
After replacing the receiver, the same PC and counter decoder still
works. It needs the two-cell head and exactly 22 rays per X digit.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Recurrent

namespace Rig

def offset (c : Rig) := c.layout.station-c.site
def reframe (c : Rig) (x : Row) : Row := fun j => x (j-c.offset)
def read (c : Rig) (x : Row) (m : Nat) := Clock.observe c.layout (c.reframe x) m
def Bounded (c : Rig) (x : Row) (m : Nat) := ∀ i, c.site+1+m<i → x i=false

variable {c : Rig} {m d : Nat} {x y : Row}

theorem agrees (l : d≤m+c.layout.ticks c.layout.capacity)
    (e : y (c.layout.station+1+m-d)=true)
    (f : ∀ j, c.layout.station+1+m-d<j → y j=false)
    (p : ∀ j, band c.w≤j →
      c.reframe x (j+(c.layout.station+m-d))=y (j+(c.layout.station+m-d))) :
    c.read x m=Clock.observe c.layout y m := by
  have a : c.layout.find y m=d := Layout.located e f l
  have u (j : Int) (h : c.layout.station+1+m-d≤j) : c.reframe x j=y j := by
    simpa only [Int.sub_add_cancel] using p (j-(c.layout.station+m-d))
      (by unfold band;omega)
  have b : c.layout.find (c.reframe x) m=d := by
    apply Layout.located _ _ l
    · rw [u _ (Int.le_refl _),e]
    intro j hj
    rw [u _ (by omega),f _ hj]
  have g : c.layout.center (c.reframe x) m d 0=c.layout.center y m d 0 :=
    p _ (by unfold band;omega)
  have v (t : Nat) :
      view (c.layout.center (c.reframe x) m d) c.layout.width t=
      view (c.layout.center y m d) c.layout.width t :=
    block (fun j h _ => p j h) t
  unfold read Clock.observe Layout.read
  simp only [a,b,g,v]

theorem now (c : Rig) (a n m : Nat) (q : Bool) (ok : n≤c.capacity) :
    c.read (c.board a q n) m=Clock.observe c.layout (c.layout.board a q n) m := by
  have k : c.layout.ticks n=n := Clock.duration rfl _
  have g : c.layout.station+1+m-↑(m+n)=c.layout.head n+1 := by rw [Layout.head,k];omega
  apply agrees (d:=m+n)
  · rw [Clock.duration (c:=c.layout) rfl]
    change m+n≤m+c.capacity
    omega
  · rw [g,c.layout.top]
  · rw [g];exact c.layout.far a q n
  intro j hj
  rw [reframe,board,Layout.board,offset,edge,Layout.head,k]
  have z := c.preserved a q n j hj
  rw [show j+(c.layout.station+m-↑(m+n))-(c.layout.station-c.site)-(c.site-n)=j by omega,
      show j+(c.layout.station+m-↑(m+n))-(c.layout.station-n)=j by omega,z]

theorem later (c : Rig) (a : Nat) (q : Bool) (t : Nat) (j : Int) :
    run (c.board a q 0) t j=Ruler.frame (c.packet a q) t (j-(c.site+t)) := by
  unfold board
  rw [translate,raw,SignedRelay.Restore.Orbit.Joint.Machine.Balance.back,Ruler.frame]
  congr 1;unfold edge;omega

theorem shifted (c : Rig) (a : Nat) (q : Bool) (t : Nat) (j : Int)
    (h : c.layout.station+↑t+band c.w≤j) :
    c.reframe (run (c.board a q 0) t) j=run (c.layout.board a q 0) t j := by
  rw [reframe,later,Layout.later,offset,
    show j-(c.layout.station-c.site)-(c.site+↑t)=j-(c.layout.station+t) by omega]
  exact Ruler.same (c.keep a q) _ _ (by omega)

theorem edgeAfter (c : Rig) (a : Nat) (q : Bool) (t : Nat) :
    run (c.board a q 0) t (c.site+1+t)=true := by
  have h := c.shifted a q t (c.layout.station+1+t) (by unfold band;omega)
  rw [reframe,offset,
    show c.layout.station+1+↑t-(c.layout.station-c.site)=c.site+1+t by omega,
    Layout.last] at h
  exact h

theorem eastAfter (c : Rig) (a : Nat) (q : Bool) (t : Nat) (j : Int)
    (hj : c.site+1+t<j) : run (c.board a q 0) t j=false := by
  have h := c.shifted a q t (j+c.offset) (by unfold band offset;omega)
  rw [reframe,Int.add_sub_cancel,Layout.later,Layout.blankLater _ _ _ _ _ (by unfold offset;omega)] at h
  exact h

theorem thenRead (c : Rig) (a m : Nat) (q : Bool) (t : Nat) (ok : t≤m) :
    c.read (run (c.board a q 0) t) m=Clock.observe c.layout (run (c.layout.board a q 0) t) m := by
  apply agrees (d:=m-t)
  · omega
  · rw [show c.layout.station+1+↑m-↑(m-t)=c.layout.station+1+t by omega,c.layout.last]
  · intro j hj
    rw [Layout.later,Layout.blankLater _ _ _ _ _ (by omega)]
  intro j hj
  exact c.shifted a q t _ (by omega)

end Rig

variable {c : Rig} {s z : Config PC} {x : Row}

theorem StateAt.read (h : StateAt c s x) {m : Nat} (e : c.Bounded x m) : c.read x m=s := by
  cases h with
  | @scan a y r fit ok =>
    rw [Rig.form,Rig.now _ _ _ _ _ ok,← Clock.form _ _ _ rfl]
    apply Clock.StateAt.read rfl (.scan fit ok)
    intro j hj
    exact (Clock.fields _ _ _ (c:=c.layout) rfl).2.2.1 _ (by omega)
  | @armed a q fit =>
    rw [c.now _ _ _ _ (Nat.zero_le _)]
    apply Clock.StateAt.read rfl (.armed fit)
    intro j hj
    exact c.layout.far a q _ _ (by unfold Layout.head;omega)
  | @done a q t fit enough p =>
    have u : t≤m := by
      by_cases b : t≤m
      · exact b
      have d := e _ (by omega : c.site+1+m<c.site+1+t)
      rw [c.edgeAfter] at d
      contradiction
    rw [c.thenRead _ _ _ _ u]
    apply Clock.StateAt.read rfl (.done fit enough p)
    intro j hj
    rw [Layout.later,Layout.blankLater _ _ _ _ _ (by omega)]

theorem StateAt.unique (h : StateAt c s x) (g : StateAt c z x) : s=z := by
  have e : ∃ m, c.Bounded x m := by
    cases h with
    | @scan a y r _ _ => exact ⟨0,fun j hj => (c.fields a r y).2.2.1 _ (by omega)⟩
    | @armed a q _ => exact ⟨0,fun j hj => c.far a q 0 _ (by unfold Rig.edge;omega)⟩
    | @done a q t _ _ _ => exact ⟨t,c.eastAfter a q t⟩
  obtain ⟨m,b⟩ := e
  exact (h.read b).symm.trans (g.read b)

end Rule30.Two.Feedback.Five.Watch.Window
