import Rule30.PentaTollEastStrikeGridFifoWritePath

/-! The first high in an arbitrarily long FIFO generates the pair.
The pair survives the unread prefix. Only after those removals can
the new command overwrite it with a fresh symbol. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Write
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

abbrev Program := Nat → Op
abbrev Command := Sum (Option Bool) Op

def stage : Command → Row → Row
  | .inl c => Append.pass c
  | .inr a => load a

theorem stagePins (c : Command) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (stage c x) (524288+n) (stage c y) := by
  cases c with
  | inl c => exact Append.passPins c h
  | inr a => exact loadPins a h

def controller : Controller Command := ⟨stage,fun c {_ _ _} h => stagePins c h⟩
def input (p : List Bool) (g : Program) (k : Nat) : Command :=
  if k<p.length then .inl p[k+1]? else .inr (g (k-p.length))
def supply (p : List Bool) (g : Program) := controller.supply (input p g)
def install (p : List Bool) (g : Program) (n r : Nat) :=
  controller.install (input p g) (p.length+n) r (Append.state p 0)
def pair (b : Bool) : StrikePort.Digit := if b then 3 else 2
def progress (p : List Bool) (g : Program) (x : Row) : Nat → StrikePort.Digit
  | 0 => pair (p.any id)
  | d+1 => advance (g d) (progress p g x d) (pickup x (p.length+d))
def state (p : List Bool) (g : Program) (x : Row) (k : Nat) :=
  if k<p.length then Append.state p k else Closed.packet (progress p g x (k-p.length))
def queue (p : List Bool) (g : Program) (x : Row) (k : Nat) :=
  if k<p.length then Append.queue p k else contents (progress p g x (k-p.length))
def event (p : List Bool) (g : Program) (x : Row) (k : Nat) :=
  if k<p.length then false else Drain.empty (progress p g x (k-p.length))

variable {p : List Bool} {g : Program} {x y : Row} {n r k : Nat}

theorem repeats (p : List Bool) (h : Controller.Repeats g n r) :
    Controller.Repeats (input p g) (p.length+n) r := by
  refine ⟨h.1,?_⟩
  intro k l
  rw [input,input,if_neg (by omega),if_neg (by omega),show k+r-p.length=k-p.length+r by omega,
    h.2 _ (by omega)]

theorem first (q : Bool) : pair q=Append.post q 0 := by cases q <;> rfl

theorem before (g : Program) (x : Row) (l : k≤p.length) :
    state p g x k=Append.state p k ∧ queue p g x k=Append.queue p k := by
  by_cases e : k<p.length
  · simp only [state,queue,if_pos e,and_self]
  rw [state,queue,if_neg e,if_neg e,Append.state,dif_neg e,Append.complete (by omega),
    Append.remaining (by omega),Nat.sub_eq_zero_of_le l,progress,first]
  exact ⟨rfl,rfl⟩

theorem after (p : List Bool) (g : Program) (x : Row) (d : Nat) :
    queue p g x (p.length+d)=contents (progress p g x d) := by
  rw [queue,if_neg (by omega),Nat.add_sub_cancel_left]

theorem update (p : List Bool) (g : Program) (x : Row) (d : Nat) :
    queue p g x (p.length+d+1)=action (g d) (queue p g x (p.length+d)) (pickup x (p.length+d)) := by
  rw [Nat.add_assoc,after,after,progress,law]

theorem empty (p : List Bool) (g : Program) (x : Row) (k : Nat) :
    event p g x k=true ↔ queue p g x k=[] := by
  by_cases l : k<p.length
  · rw [queue,event,if_pos l,if_pos l,Append.before l]
    simp
  rw [queue,event,if_neg l,if_neg l,(Drain.layout _ false).2.2]

theorem persists (e : queue p g x k=[]) (d : Nat) : queue p g x (k+d)=[] := by
  have l : p.length≤k := by
    apply Nat.le_of_not_lt
    intro l
    rw [queue,if_pos l,Append.before l] at e
    contradiction
  induction d with
  | zero => exact e
  | succ d ih =>
    have w := update p g x (k+d-p.length)
    rw [show p.length+(k+d-p.length)=k+d by omega,ih] at w
    exact w.trans (by simp [action])

structure Round (x y : Row) (s : Quint.Label) (b : Bool) : Prop where
  contact : run x 69556 (-8)=b
  window : Window (run x 69537) b
  sparse : Sparse.Zone (run x 69537) b
  ready : b=true → Plate.Ready (run x 69537)
  next : Held (run x 524288) y s

theorem slot (h : Held (run x (524288*k)) (supply p g k) (state p g x k)) :
    Round (run x (524288*k)) (supply p g (k+1)) (state p g x (k+1)) (event p g x k) := by
  have v : Held (run x (524288*k)) (stage (input p g k) (supply p g (k+1))) (state p g x k) :=
    ⟨h.base.trans (controller.assembled (input p g) k),h.data⟩
  by_cases l : k<p.length
  · rw [input,if_pos l,stage,state,if_pos l,Append.state,dif_pos l] at v
    rw [(before g x (show k+1≤p.length by omega)).1,Append.next l,event,if_pos l]
    have w := (Append.preliminary _ _ _ v).1
    exact ⟨w.contact,w.window,w.sparse,by simp,w.next⟩
  rw [input,if_neg l,stage,state,if_neg l] at v
  rw [state,if_neg (by omega),event,if_neg l,show k+1-p.length=k-p.length+1 by omega,
    progress,show p.length+(k-p.length)=k by omega,pickup,run_add]
  obtain ⟨c,w,s,b,f⟩ := cycle _ (i:=progress p g x (k-p.length)) v
  exact ⟨c,w,s,fun _ => b,f⟩

theorem runs (h : Held x (supply p g 0) (Append.state p 0)) (k : Nat) :
    Held (run x (524288*k)) (supply p g k) (state p g x k) := by
  induction k with
  | zero => rw [(before g x (Nat.zero_le p.length)).1];exact h
  | succ k ih =>
    have a := (slot ih).next
    rw [Nat.mul_succ,run_add]
    exact a

theorem built (p : List Bool) (h : Controller.Repeats g n r) (u : List Bool) :
    (install p g n r).row u=controller.row (input p g) (Append.state p 0) u :=
  controller.built (repeats p h)
    (fun k => (runs (p:=p) (g:=g) (controller.seed (input p g) (Append.state p 0) []) k).base) u

theorem seed (p : List Bool) (h : Controller.Repeats g n r) (u : List Bool) :
    Held ((install p g n r).row u) (supply p g 0) (Append.state p 0) := by
  rw [built p h]
  exact controller.seed _ _ _

theorem east (p : List Bool) (h : Controller.Repeats g n r) (u : List Bool) (j : Int) (l : 8≤j) :
    (install p g n r).row u j=u[(j-8).toNat]?.getD false := by
  rw [built p h,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem registers (p : List Bool) (h : Controller.Repeats g n r) (u : List Bool) (k : Nat) :
    let x := (install p g n r).row u
    run x (524288*k) 7=(queue p g x k).headD false ∧
    (run x (524288*k+69556) (-8)=true ↔ queue p g x k=[]) := by
  dsimp only
  have a := runs (seed p h u) k
  refine ⟨(Stem.sample a 7 (by decide)).trans ?_,?_⟩
  · by_cases e : k<p.length
    · rw [state,queue,if_pos e,if_pos e,Append.head]
    rw [state,queue,if_neg e,if_neg e,(Closed.observe _).1]
  rw [run_add,(slot a).contact,empty]

theorem pulse (p : List Bool) (h : Controller.Repeats g n r) (u : List Bool) (t : Nat) :
    let x := (install p g n r).row u
    Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ queue p g x k=[] := by
  dsimp only
  let x := (install p g n r).row u
  have w : Window.Tracks x (event p g x) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p h u) k)).window
  have z : Sparse.Tracks x (event p g x) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p h u) k)).sparse
  rw [Sparse.equivalent z w,Window.equivalent w,Window.allTicks w]
  simp only [empty,x]

theorem exactTimes (p : List Bool) (h : Controller.Repeats g n r) (u : List Bool) (t : Nat) :
    let x := (install p g n r).row u
    Plate.alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ queue p g x k=[] := by
  refine Plate.exactTimes (pulse p h u) ?_ t
  intro k q
  have e := (empty _ _ _ _).mpr q
  have a := slot (runs (seed p h u) k)
  rw [run_add,run_add]
  exact ⟨a.ready e,a.contact.trans e⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Write
