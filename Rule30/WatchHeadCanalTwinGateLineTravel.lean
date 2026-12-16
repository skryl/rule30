import Rule30.WatchHeadCanalTwinGateLineFlow
import Rule30.WatchHeadCanalMeterThirteenLinkGate

/-! At distance D, translate the orbit so that every installation
has physical sites 0 and −3 as the fixed receivers. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
open Meter.Thirteen
open Link (near nearRun)
open Two (Data)
set_option Elab.async false

def links (n : Nat) := 10+13*n
def distance (n : Nat) : Int := 451+533*↑n
def arrival (n : Nat) (p : Data) (a : Mode) := 17+release p a+129*links n
def remote (x : Row) (a : Mode) (n t : Nat) := near (path x a t) (-distance n)

variable {x : Row} {p : Data} {a : Mode} {n t : Nat} {b : Int}

theorem observed (x : Row) (n : Nat) : remote x none n=run (near x (-distance n)) := by
  funext t
  rw [remote,ordinary,nearRun]

theorem align (n : Nat) :
    -distance n= -41-41*↑(links n) ∧ -distance n= -164-41*↑(7+13*n:Nat) := by
  unfold distance links;omega

theorem reach (h : Lower x b t) (k : Nat) :
    Lower x (b-41*↑k) (t+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show b-41*↑(k+1:Nat)=b-41*↑k-41 by omega,←Nat.add_assoc]
    exact ih.west

theorem Ordered.waiting (h : Ordered x p) (n : Nat) (a : Mode) (e : t<tick a) :
    ¬hit (remote x a n t) 0 := by
  have g : ¬hit (run x t) (-distance n) := by
    by_cases l : t<17
    · rw [(align n).2];exact h.boot.1.dark _ _ l
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [run_add,(align n).1]
    exact (h.prior a).1.dark _ _ (by unfold tick at e;omega)
  rw [remote,path,if_pos e]
  simpa only [hit,near,Int.add_zero,Int.zero_add] using g

theorem resumed (x : Row) (a : Mode) (n i : Nat) :
    remote x a n (tick a+i)=near (run (shot x a) i) (-distance n) := by
  rw [remote,after]

theorem Ordered.delivery (h : Ordered x p) (e : sends p a=true) (n : Nat) :
    Pulse (remote x a n (arrival n p a)) 0 ∧
    ∀i<arrival n p a,¬hit (remote x a n i) 0 := by
  have s := h.send e
  have r := deliver s.1 s.2 (links n)
  rw [←(align n).1] at r
  have k := limits p a
  rw [show arrival n p a=tick a+(release p a-delay a+129*links n) by
        unfold arrival tick;omega,resumed]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i;rw [near,show -distance n+(0-↑i)= -distance n-↑i by omega,r.2.1]
  · intro i l;rw [near,show -distance n+(0+1+↑i)= -distance n+1+↑i by omega]
    exact r.2.2 i l
  intro i l
  by_cases g : i<tick a
  · exact h.waiting _ _ g
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  rw [resumed]
  simpa only [hit,near,Int.add_zero,Int.zero_add] using r.1.2 j (by omega)

theorem Ordered.noReturn (h : Ordered x p) (e : sends p a=false) (n t : Nat) :
    ¬hit (remote x a n t) 0 := by
  by_cases l : t<tick a
  · exact h.waiting _ _ l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [resumed,(align n).1]
  simpa only [hit,near,Int.add_zero,Int.zero_add] using h.mute e (links n) j

theorem Ordered.rhythm (h : Ordered x p) (n : Nat) (a : Mode) (f : ∀i<t,¬hit (remote x a n i) 0) :
    Lower (remote x a n t) 0 (11+t) := by
  induction t with
  | zero =>
    have r := reach h.1.1 (7+13*n)
    rw [←(align n).2] at r
    intro i
    rw [remote,path,if_pos (by unfold tick;omega),near,
      show -distance n+(0-↑i)= -distance n-↑i by omega]
    exact r.phase (by omega) i
  | succ i ih =>
    by_cases e : i+1=tick a
    · have r := reach (h.switch a).1 (links n)
      rw [←(align n).1] at r
      intro j
      rw [e,←Nat.add_zero (tick a),resumed x a n 0,near,show -distance n+(0-↑j)= -distance n-↑j by omega]
      exact r.phase (by unfold links tick;omega) j
    have q : remote x a n (i+1)=Rule30.step (remote x a n i) := by
      by_cases w : i<tick a
      · rw [remote,path,if_pos (by omega),remote,path,if_pos w,←nearRun,←nearRun]
        rfl
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt w)
      rw [Nat.add_assoc,resumed,resumed,←nearRun,←nearRun]
      rfl
    rw [q,←Nat.add_assoc]
    exact (ih (fun k l => f k (by omega))).next (f _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
