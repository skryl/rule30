import Rule30.DoubleLiveLiftFork

/-!
Walks in physical ticks. A fresh outward leg may always be
started to the right of the stationary detector, after clock
startup. This is a legal choice of the ordinary route.
-/
namespace Rule30.Two.Lift
open Ruler (frame)
open Ladder (beat install program PC)

inductive Walk (r : Nat → Int) (x : Row) (s i : Nat) : Nat → Nat → Nat → Prop
  | start : Walk r x s i s i 0
  | next {t j k u l : Nat} (prior : Walk r x s i t j k)
      (route : Route r (frame x t) j l u) : Walk r x s i (t+310*u) l (k+1)

variable {r : Nat → Int} {x : Row} {s i j k l m n p t u v : Nat} {o : Bool}

theorem after (x : Row) (t k : Nat) : frame x (t+310*k)=beat (frame x t) k :=
  Ruler.add _ _ _

theorem Walk.chain (h : Walk r x s i t j k) (g : Walk r x t j u l m) :
    Walk r x s i u l (k+m) := by
  induction g with
  | start => exact h
  | next a z ih => exact ih.next z

private theorem successor (c : Config PC) (a : Nat) :
    iterateSource (step program) c (a+1)=step program (iterateSource (step program) c a) := by
  induction a generalizing c with
  | zero => rfl
  | succ a ih => exact ih _

theorem Walk.law (h : Walk r x s i t j k) (a : Ready r (frame x s) i) :
    s+k≤t ∧ Ready r (frame x t) j ∧
      read r j (frame x t)=iterateSource (step program) (read r i (frame x s)) k := by
  induction h with
  | start => exact ⟨Nat.le_refl _,a,rfl⟩
  | next p g ih =>
    obtain ⟨b,d,e⟩ := ih.2.1.law g
    have := ih.1
    rw [after,successor,e,ih.2.2]
    exact ⟨by omega,d,rfl⟩

theorem Window.sweep (h : Window r (frame x t) i n o k) :
    ∃ u, t≤u ∧ Walk r x t (level n i) u (level n i) k ∧ Window r (frame x u) i n o 0 := by
  induction k generalizing t with
  | zero => exact ⟨t,Nat.le_refl _,.start,h⟩
  | succ k ih =>
    have p : Walk r x t (level n i) (t+310*(stride n*1)) (level n i) 1 :=
      Walk.next .start (by rw [h.route,if_neg (by omega)];exact ⟨rfl,rfl⟩)
    have a : Window r (frame x (t+310*(stride n*1))) i n o k := by
      rw [after];exact h.move
    obtain ⟨u,b,w,g⟩ := ih a
    exact ⟨u,by omega,by rw [Nat.add_comm k 1];exact p.chain w,g⟩

theorem Idle.prepare (h : Idle r (frame x t) j n) (a : n%2=1) :
    ∃ u, Walk r x t j u j 1 ∧ Idle r (frame x u) j (n+1) := by
  exact ⟨_,Walk.next .start (by rw [h.route,if_pos a];exact ⟨rfl,rfl⟩),
    by rw [after];exact h.boost a⟩

theorem Idle.load (h : Idle r (frame (install i j) t) p n) (a : n%2≠1) :
    ∃ k u, p<level (n+1) k ∧ Walk r (install i j) t p u (level (n+1) k) 1 ∧
      Window r (frame (install i j) u) k (n+1) true (2*(n+1)) ∧
      Ladder.endTime i j≤u ∧ 11<↑u+r (level (n+1) k) := by
  let d := inc r (frame (install i j) t) n false
  have f : Stored r (frame (install i j) (t+310*d)) (n+1) false := by
    rw [after];exact h.grow
  have z := Ladder.tail i j
  rw [←Ladder.encoded] at z
  let e := Ladder.endTime i j
  let m := e+Quick.Decade.span e+200
  obtain ⟨k,b,g,l,v⟩ := far_gate f.field p (n+1) m
  obtain ⟨u,c⟩ := crosses z f.field (m:=e) (n:=n+1) (i:=k)
    (by unfold m e at l;unfold e;omega) v
  rw [after] at g
  let y := t+310*(d+stride (n+1)*b)
  have w : Walk r (install i j) t p y (level (n+1) k) 1 :=
    Walk.next .start (by rw [h.route,if_neg a];exact ⟨k,b,g,rfl,rfl⟩)
  have rdy : Window r (frame (install i j) y) k (n+1) true (2*(n+1)) := by
    rw [show y=t+310*(d+stride (n+1)*b) from rfl,after,Ladder.combine]
    exact h.launch a g
  change e≤310*(stride (n+1)*b) at u
  exact ⟨k,y,g.1,w,rdy,by change e≤y;unfold y;omega,by unfold y;omega⟩

theorem Window.returning (h : Window r (frame x t) i n true 0) :
    Walk r x t (level n i) (launch t i n) (level n i) 1 ∧
      Window r (frame x (launch t i n)) i n false (2*n) := by
  exact ⟨Walk.next .start (by rw [h.route];exact ⟨rfl,rfl⟩),
    by rw [launch,after];exact h.reverse.2.1⟩

theorem Window.open (h : Window r (frame x t) i n false 0) :
    ∃ u, Walk r x t (level n i) u (level n i) 1 ∧ Idle r (frame x u) (level n i) n := by
  exact ⟨t+310*unlock n,Walk.next .start (by rw [h.route];exact ⟨rfl,rfl⟩),
    by rw [after];exact h.rise.2⟩

end Rule30.Two.Lift
