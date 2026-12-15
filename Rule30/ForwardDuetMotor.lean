import Rule30.ForwardDuetPath

/-!
A local trajectory for each cursor. During one active strobe the
follower waits or follows its current ray for the same number
of ticks. The two scenes are environmental views. No transition
inspects a position, a strobe number or a previous scene.
-/
namespace Rule30.ForwardDuet
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open ForwardPulse (Sensor during)
open ForwardTandem (Rate Place Cursor Film Aligned degree advance)

structure Stage where
  main : Sensor
  passive : Row
  phase : Fin 28

def seed (x y : Row) : Stage := ⟨⟨x,.ready⟩,y,0⟩

def step (d : Nat) (r : Rate) (s : Stage) : Stage :=
  ⟨during s.main (budget d 1),
    if s.phase.val%4<degree r then frame s.passive (budget d 1) else s.passive,
    ⟨(s.phase.val+1)%28,Nat.mod_lt _ (by decide)⟩⟩

inductive Pass (d : Nat) (r : Rate) : Stage → Stage → Prop
  | stop {s} : signal d (step d r s).main → Pass d r s (step d r s)
  | more {s t} : ¬signal d (step d r s).main →
      Pass d r (step d r s) t → Pass d r s t

def Ride (d : Nat) (r : Rate) (x y z w : Row) (h : Nat) :=
  ∃ s, Pass d r (seed x y) s ∧ z=s.main.scene ∧ w=s.passive ∧ h=s.phase.val%7

variable {d : Nat} {r : Rate} {x y z w z' w' : Row} {h k : Nat}

theorem Pass.unique {s t u : Stage} (a : Pass d r s t) (b : Pass d r s u) : t=u := by
  induction a generalizing u with
  | stop q => cases b <;> simp_all
  | more q _ ih =>
    cases b with
    | stop f => exact False.elim (q f)
    | more _ g => exact ih g

theorem Ride.unique (a : Ride d r x y z w h) (b : Ride d r x y z' w' k) :
    z=z' ∧ w=w' ∧ h=k := by
  obtain ⟨s,p,rfl,rfl,rfl⟩ := a
  obtain ⟨t,q,rfl,rfl,rfl⟩ := b
  obtain rfl := p.unique q
  exact ⟨rfl,rfl,rfl⟩

theorem combine (s : Sensor) (m n : Nat) :
    during s (m+n)=during (during s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,during,during,ih]

theorem times (d m n : Nat) : budget d (m+n)=budget d m+budget d n := Nat.mul_add ..

def mirror (d : Nat) (a : Cursor) (u : Nat) (x y : Row) (s : Place) : Stage :=
  ⟨drive d x (s.lead-a.time),frame y (budget d (s.follow-u)),s.phase⟩

variable {a b : Cursor} {s t : Place} {u v : Nat}

theorem first (d : Nat) (a : Cursor) (u : Nat) (x y : Row) :
    mirror d a u x y ⟨a.time,u,0⟩=seed x y := by
  simp [mirror,drive,budget,during,Ruler.origin,seed]

theorem stay (d : Nat) (r : Rate) (x y : Row) (i : a.time≤s.lead) (j : u≤s.follow) :
    mirror d a u x y (advance r s)=step d r (mirror d a u x y s) := by
  simp only [mirror,advance,step,drive,
    show s.lead+1-a.time=s.lead-a.time+1 by omega,times,combine]
  split
  · rw [show s.follow+1-u=s.follow-u+1 by omega,times,Ruler.add]
  rw [Nat.add_zero]

variable {p : Program} {L : Film} {m : Nat}

theorem strobe (g : Aligned p L a m) (f : Seat L a x) (r : Rate) (y : Row)
    (i : a.time≤s.lead) (j : u≤s.follow) :
    signal (data p).length
      (step (data p).length r (mirror (data p).length a u x y s)).main ↔
      ForwardTandem.blank (L (s.lead+1)) a.ray=true := by
  rw [←stay _ _ _ _ i j,mirror]
  simp only [test g f,advance,show a.time+(s.lead+1-a.time)=s.lead+1 by omega]

theorem passage (g : Aligned p L a m) (f : Seat L a x) (y : Row)
    (l : ForwardTandem.Chase L a.ray r s t)
    (i : a.time≤s.lead) (j : u≤s.follow) :
    Pass (data p).length r (mirror (data p).length a u x y s)
      (mirror (data p).length a u x y t) := by
  induction l with
  | stop z =>
    rw [stay _ _ _ _ i j]
    exact .stop ((strobe g f r y i j).mpr z)
  | @step s _ z _ ih =>
    refine .more (fun w => ?_) ?_
    · have b := (strobe g f r y i j).mp w
      rw [z] at b;contradiction
    have w := ForwardTandem.speed r s
    rw [←stay _ _ _ _ i j]
    exact ih (by omega) (by omega)

theorem transported (g : Aligned p L a m) (f : Seat L a x) (y : Row)
    (l : ForwardTandem.Link L r a u b v h) :
    ∃ z, Ride (data p).length r x y z (frame y (budget (data p).length (v-u))) h ∧
      Seat L b z := by
  have q := l.forward g.high.1
  obtain ⟨i,j,_,rfl⟩ := l
  have a' := passage g f y j (Nat.le_refl _) (Nat.le_refl _)
  rw [first] at a'
  exact ⟨_,⟨_,a',rfl,rfl,rfl⟩,
    handoff g f (show a.time+(b.time-a.time)=b.time by omega) q.2.1 j.later.2.2.2⟩

end Rule30.ForwardDuet
