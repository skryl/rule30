import Rule30.ForwardDelayLane
import Rule30.WatchHeadContact

/-!
A passive observer of two adjacent sites. It travels right until
the first right 1, follows the approaching 01 pair to the left,
and parks on the two right-going rays at first contact. A single
bit of finite control records which of those rays was touched.
-/
namespace Rule30.ForwardPulse
open Ruler (frame)
open ForwardDelay (view move)

inductive Mode
  | ready
  | chase
  | held (left : Bool)
  deriving DecidableEq, Repr

def latch (m : Mode) (l r : Bool) : Mode :=
  match m with
  | .held side => .held side
  | _ =>
    if r then if l then .held true else .chase
    else if m=.ready then .ready else .held false

def shift : Mode → Int
  | .chase => -2
  | _ => 0

structure Sensor where
  scene : Row
  control : Mode

def Sensor.update (p : Sensor) := latch p.control (p.scene (-1)) (p.scene 0)

def tick (p : Sensor) : Sensor :=
  ⟨view p.scene 1 (shift p.update),p.update⟩

def during (p : Sensor) : Nat → Sensor
  | 0 => p
  | n+1 => tick (during p n)

def side : Mode → Int
  | .held true => -1
  | _ => 0

structure Report where
  scene : Row
  bit : Bool

def window (t : Nat) (x : Row) : Report :=
  let s := during ⟨x,.ready⟩ t
  ⟨s.scene,s.scene (side s.control)⟩

/-- Each tick shifts the observed pair exactly one site right or
left. The motion is selected by the two current bits and control. -/
theorem speed (p : Sensor) :
    ∃ v : Int, (v=1 ∨ v= -1) ∧ ∀ i, (tick p).scene i=run p.scene 1 (i+v) := by
  refine ⟨shift p.update+1,?_,?_⟩
  · cases p.update <;> simp [shift]
  intro i
  change run p.scene 1 (shift p.update+i+↑(1:Nat))=_
  rw [show shift p.update+i+↑(1:Nat)=i+(shift p.update+1) by omega]

def rail (s : Int) (k : Nat) := s-2*↑k

theorem pair (x : Row) (s : Int) (k : Nat) :
    view x k (rail s k) (-1)=run x k (s-↑k-1) ∧
    view x k (rail s k) 0=run x k (s-↑k) := by
  unfold view frame rail
  rw [show s-2*↑k+(-1)+↑k=s-↑k-1 by omega,
    show s-2*↑k+0+↑k=s-↑k by omega]
  exact ⟨rfl,rfl⟩

variable {x : Row} {s : Int} {d n t : Nat}

theorem dark (c : HeadContact.Clear x s d) (a : 2*n<d) (b : t<n) :
    view x t (rail s n) 0=false := by
  rw [ForwardDelay.here,rail]
  by_cases e : t=0
  · rw [e,Ruler.origin,c _ (by omega) (by omega)]
  rw [frame,HeadBoundary.clear (by omega) (fun i lo hi => c i (by omega) (by omega)),
    c (s-2*↑n) (by omega) (by omega),c _ (by omega) (by omega)]
  rfl

theorem flight (p : x s=true) (h : HeadContact.Stops x s d)
    (a : 2*n<d) (b : t≤d/2) :
    during ⟨view x 0 (rail s n),.ready⟩ t =
      ⟨view x t (rail s (max n t)),if t≤n then .ready else .chase⟩ := by
  induction t with
  | zero => simp [during]
  | succ t ih =>
    rw [during,ih (by omega),tick,Sensor.update]
    by_cases e : t<n
    · have g := dark ((HeadContact.reaches_iff p).mp h.1) a e
      simp only [Nat.max_eq_left (by omega : t≤n),Nat.max_eq_left (by omega : t+1≤n),
        if_pos (by omega : t≤n),if_pos (by omega : t+1≤n),g]
      simp [latch,shift,move]
    have f := (h.contact p).1 t (by omega)
    have v := pair x s t
    have z :
        latch (if t≤n then .ready else .chase)
          (view x t (rail s t) (-1)) (view x t (rail s t) 0)=.chase := by
      rw [v.1,v.2,f.1,f.2]
      split <;> rfl
    simp only [Nat.max_eq_right (by omega : n≤t),Nat.max_eq_right (by omega : n≤t+1),
      if_neg (by omega : ¬t+1≤n),z]
    rw [move,show rail s t+shift .chase=rail s (t+1) by simp only [rail,shift];omega]

theorem contact (p : x s=true) (h : HeadContact.Stops x s d) (a : 2*n<d) :
    during ⟨view x 0 (rail s n),.ready⟩ (d/2+1) =
      ⟨view x (d/2+1) (rail s (d/2)),.held (decide (d%2=1))⟩ := by
  rw [during,flight p h a (Nat.le_refl _),Nat.max_eq_right (by omega : n≤d/2),
    tick,Sensor.update]
  have f := (h.contact p).2
  have v := pair x s (d/2)
  have z :
      latch (if d/2≤n then .ready else .chase)
        (view x (d/2) (rail s (d/2)) (-1)) (view x (d/2) (rail s (d/2)) 0)=
          .held (decide (d%2=1)) := by
    rw [v.1,v.2]
    by_cases e : d%2=0
    · rw [if_pos e] at f
      rw [if_neg (by omega : ¬d/2≤n),f,decide_eq_false (by omega : ¬d%2=1)]
      rfl
    rw [if_neg e] at f
    rw [f.1,f.2,decide_eq_true (by omega : d%2=1)]
    split <;> rfl
  simp only [z,shift,move,Int.add_zero]

theorem parked (p : x s=true) (h : HeadContact.Stops x s d)
    (a : 2*n<d) (b : d/2<t) :
    during ⟨view x 0 (rail s n),.ready⟩ t =
      ⟨view x t (rail s (d/2)),.held (decide (d%2=1))⟩ := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t=d/2
    · rw [e,contact p h a]
    rw [during,ih (by omega)]
    simp [tick,Sensor.update,latch,move,shift]

theorem read (p : x s=true) (h : HeadContact.Stops x s d)
    (a : 2*n<d) (b : d/2<t) :
    window t (view x 0 (rail s n)) =
      ⟨view x t (rail s (d/2)),frame x t (s-↑d)⟩ := by
  rw [window,parked p h a b]
  have e : rail s (d/2)+side (.held (decide (d%2=1)))=s-↑d := by
    unfold rail
    by_cases v : d%2=1
    · rw [decide_eq_true v];simp only [side];omega
    rw [decide_eq_false v];simp only [side];omega
  simp only [view,e]

end Rule30.ForwardPulse
