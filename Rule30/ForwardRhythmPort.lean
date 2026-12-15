import Rule30.ForwardRhythmClock

/-!
The probe moves left on 01 until the first departure. At contact
the side latch selects the ray. Waiting on this ray for a known
multiple of its half-period gives one exact XOR bit.
-/
namespace Rule30.ForwardRhythm
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel data budget code launch)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast start AtLevel)
open ForwardEdge (Port At film face face_at)
open ForwardLocal (Locate Live offset)

def Seek (a : Desk) (z : Port) :=
  z.pose.time=a.time ∧ Locate a.lag a.scene z.pose.lag z.pose.scene z.lower

def changed (d : Nat) (z : Port) (t : Nat) :=
  z.pose.scene (offset z.lower) ^^ frame z.pose.scene (budget d t) (offset z.lower)

def Ready (p : Program) (O : Nat) (a : Desk) := Live p (film p O) O a

variable {p : Program} {O j k t T U : Nat} {a : Desk} {z y : Port}

theorem Seek.unique (h : Seek a z) (g : Seek a y) : z=y := by
  have u := h.1.trans g.1.symm
  obtain ⟨i,l,q⟩ := h.2.unique g.2
  cases z with
  | mk b _ =>
    cases y with
    | mk c _ =>
      cases b
      cases c
      simp_all

theorem initial (p : Program) (w : Word) :
    Ready p (launch 0 w) (start (data p).length ((code p).row w)) := by
  have e : Queue.Echo.rows (data p).length ((code p).row w)=film p (launch 0 w) := by
    funext i
    rw [Queue.Echo.rows,Queue.encoded]
    exact (panel p).clock (launch 0 w) i
  have u := (ForwardLocal.installed p w).2
  rw [e] at u
  exact u

theorem Ready.move (h : Ready p O a) (m : AtLevel (O+a.time) j) (l : a.time≤t)
    (w : AtLevel (O+t) k) (e : j≤k) : Ready p O (coast (data p).length a t) :=
  (ForwardLocal.follows (p:=p) (O:=O) (L:=film p O) (fun _ => rfl)).move h m l w e

theorem Ready.seek (h : Ready p O a) (date : O+a.time=T) (level : AtLevel T j) :
    ∃ z, Seek a z ∧ At p O z j T := by
  obtain ⟨r,f,v,q⟩ := h
  have u := face_at (p:=p) date level
  obtain ⟨m,e⟩ := level
  rw [←date] at e
  have i : r=(panel p).tap j := f.anchor e
  subst r
  refine ⟨_,⟨rfl,?_⟩,u⟩
  rw [q]
  exact ForwardLocal.located u.aligned v

theorem ready (h : At p O z j T) : Ready p O z.pose := by
  refine ⟨_,?_,Nat.le_of_eq h.delay,?_⟩
  · have i := h.aligned
    rw [←h.date] at i
    exact i
  rw [h.scene,film,h.date]

theorem freeze (h : At p O z j T) (t : Nat) (l : AtLevel (T+t) j) :
    At p O ⟨coast (data p).length z.pose (z.pose.time+t),z.lower⟩ j (T+t) := by
  refine ⟨by simp only [coast,←Nat.add_assoc,h.date],l,h.delay,h.side,?_⟩
  have f := ForwardLocal.follows_ray h.aligned t z.pose.lag
  simp only [ForwardEdge.index,film,←Nat.add_assoc,h.date] at f
  simp only [coast,h.scene,Nat.add_sub_cancel_left,f]

theorem classify (h : At p O z j T) (m : Nat) (e : t=2^j*m) :
    changed (data p).length z t=decide (m%2=1) := by
  let q := panel p
  have r : Rightmost (frame (q.stream T) (budget (data p).length (2^j))) (q.stream T)
      (q.tap j) := by
    have u := q.stride T j 1
    have i := q.periodic T j 1
    rw [Nat.mul_one] at u i
    change Rightmost (q.after (q.stream T) (2^j)) _ _
    rw [q.clock]
    exact ⟨by rw [u];simp,i⟩
  have s := h.position
  unfold ForwardEdge.ray at s
  rw [changed,h.scene,ForwardDelay.along,ForwardDelay.view,ForwardDelay.view,s,e]
  generalize budget_eq : budget (data p).length (2^j)=H at r
  have k : budget (data p).length (2^j*m)=H*m := by rw [←budget_eq,budget,budget];ac_rfl
  rw [k]
  change (frame (q.stream T) z.pose.lag (q.tap j) ^^
    frame (q.stream T) (z.pose.lag+H*m) (q.tap j))=_
  by_cases b : m%2=1
  · rw [decide_eq_true b,show H*m=2*H*(m/2)+H by
      rw [Nat.mul_comm 2 H,Nat.mul_assoc,←Nat.mul_succ,show (2*(m/2)).succ=m by omega],
      ←Nat.add_assoc,Bool.eq_not_of_ne (ForwardDelay.shifted r _).1,
      ForwardDelay.repeated r]
    simp
  rw [decide_eq_false b,show H*m=2*H*(m/2) by
      rw [Nat.mul_comm 2 H,Nat.mul_assoc,show 2*(m/2)=m by omega],
      ForwardDelay.repeated r,Bool.xor_self]

end Rule30.ForwardRhythm
