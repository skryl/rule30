import Rule30.TrackSpoolSpindleThreadExit

/-!
A strip of independently placed commands occupies the region between
two letters. A final Hold permits an arbitrary western program. The
entry, the Hold and that program are independent of every operand.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open Packet (Has)
open Rule30.Forward (Op packet)
open StripPlan (Part)
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def data (w : Nat → Op) (n k : Nat) : Op := if k<n then w k else hold
def commands (w : Nat → Op) (n : Nat) : Nat → Op
  | 0 => flip
  | i+1 => data w n i
def time (n : Nat) := 60+312*(n+2)+8
def endAt (j : Int) (n : Nat) := cut j (n+1)-16

structure Mounted (x : Row) (j : Int) (b : Bool) (w : Nat → Op) (n : Nat)
    (ps : List Part) : Prop where
  openGate : Enter x j b
  chain : Belt x j (data w n) (n+1)
  stock : loaded x (cut j (n+1)) (60+312*(n+2)) (outlet::ps)

variable {x y : Row} {j : Int} {w : Nat → Op} {b d : Bool} {i n : Nat} {ps : List Part}

theorem correct (w : Nat → Op) (n : Nat) (b : Bool) (l : i≤n) :
    folded (!b) (commands w n) (i+1)=folded b w i := by
  induction i with
  | zero => change Forward.act flip (!b)=b;cases b <;> decide
  | succ i ih =>
    change Forward.act (data w n i) (folded (!b) (commands w n) (i+1))=
      Forward.act (w i) (folded b w i)
    rw [ih (by omega),data,if_pos (by omega)]

theorem result (w : Nat → Op) (n : Nat) (b : Bool) :
    folded (!b) (commands w n) (n+2)=folded b w n := by
  change Forward.act (data w n n) (folded (!b) (commands w n) (n+1))=_
  rw [correct w n b (Nat.le_refl _),data,if_neg (by omega)]
  cases folded b w n <;> rfl

theorem Mounted.early (h : Mounted x j b w n ps) : Before x (cut j (n+1)) 0 60 := by
  have g := h.chain n (by omega)
  rw [data,if_neg (by omega)] at g
  exact g.early

theorem Mounted.idle (h : Mounted x j b w n ps) :
    Belt (frame x 60) j (data w n) (n+1) := by
  intro k l
  have a := h.chain k l
  cases k with
  | zero =>
    apply a.fresh (d:=flip)
    rw [show cut j (0+1)+456=j by unfold cut;omega]
    exact h.openGate.1.replace (by decide) leads
  | succ k =>
    apply a.fresh (d:=data w n k)
    rw [show cut j (k+1+1)+456=cut j (k+1) by unfold cut;omega]
    exact fun r u => h.chain k (by omega) r (by omega)

theorem Mounted.go (h : Mounted x j b w n ps) (a : boot y j d)
    (u : ∀r,r<j → y r=frame x 60 r) :
    Belt y (j+456) (commands w n) (n+2) ∧
    loaded y (cut (j+456) (n+2)) (312*(n+2)) (outlet::ps) := by
  constructor
  · intro k l
    cases k with
    | zero =>
      rw [show cut (j+456) (0+1)=j by unfold cut;omega]
      exact a.1
    | succ k =>
      intro r z
      change r<456 at z
      rw [show cut (j+456) (k+1+1)=cut j (k+1) by unfold cut;omega,u _ (by unfold cut;omega)]
      exact h.idle k (by omega) r z
  rw [show cut (j+456) (n+2)=cut j (n+1) by unfold cut;omega]
  intro i l
  rw [u _ (by unfold cut;omega)]
  exact h.stock.wait h.early i l

theorem Mounted.execute (h : Mounted x j b w n ps) (a : boot y j d)
    (u : ∀r,r<j → y r=frame x 60 r) :
    (∀i,i≤n → Register (frame y (312*(i+1))) (cut j i) (folded d w i)) ∧
    X (frame y (312*(n+2)+8)) (endAt j n) (folded d w n) ∧
    StripPlan.Ready (frame y (312*(n+2)+8)) (endAt j n) ps := by
  obtain ⟨q,t⟩ := h.go a u
  constructor
  · intro i l
    have z := (q.visit a.2 (i:=i+1) (by omega)).1
    rw [correct w n d l,show cut (j+456) (i+1)=cut j i by unfold cut;omega] at z
    exact z
  have g := q.transfer a.2 (by rw [commands,data,if_neg (by omega)]) t
  dsimp only at g
  rw [result,show cut (j+456) (n+2)=cut j (n+1) by unfold cut;omega] at g
  exact g

end Rule30.TrackSpool.Spindle.Thread
