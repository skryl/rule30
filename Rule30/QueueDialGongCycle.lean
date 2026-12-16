import Rule30.QueueDialGongWrite

/-! Initialize from the literal input, then repeat deletion and conditional writing using only positive returns and the raw tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "unitClock" => Portico.unit

def boot (q : Clock) (j : Nat) (w : Word) (t : Nat) :=
  ∃u d,first q (j+1) q.x q.x u ∧ push q j (frame q.x u) w d ∧ t=u+d

def action (p : CTS.Program) (q : Clock) (n j l : Nat) (x : Row) (t k : Nat) :=
  let v := production p (3*n) (exposes q j x)
  ∃u d,first q (j+4) x q.x u ∧ push q (j+3+3*(l-1)) (frame x u) v d ∧
    t=u+d ∧ k=l-1+v.length

variable (q : Clock) (z : q.P=1)
include z

theorem startup (j : Nat) (w : Word) (t : Nat) :
    boot q j w t ↔ t=release j w := by
  have e (u : Nat) : frame q.x u=q.row u := by rw [Clock.row,z,Nat.one_mul]
  have f (u : Nat) : first q (j+1) q.x q.x u ↔ u=2^(j+1) := by
    have a := self q z (j+1) 0 u
    rw [q.zero] at a;exact a
  have h : release j w=2^(j+1)+2^j*body w := by
    rw [release,Nat.pow_succ,Nat.mul_add,Nat.add_comm]
  rw [boot,h]
  constructor
  · rintro ⟨u,d,a,g,rfl⟩
    rw [e] at g;rw [(f _).mp a,(pushed q z ..).mp g]
  intro g
  exact ⟨_,2^j*body w,(f _).mpr rfl,by rw [e];exact (pushed q z ..).mpr rfl,g⟩

theorem cycle (p : CTS.Program) (j n : Nat) (b : Bool) (w : Word) (t k : Nat) :
    action p q n j (b::w).length (q.row (release j (b::w))) t k ↔
      release j (b::w)+t=release (j+3) (w++production p (3*n) b) ∧
      k=(w++production p (3*n) b).length := by
  simp only [action,head,List.length_cons,Nat.add_sub_cancel,List.length_append]
  let u := release (j+3) w-release j (b::w)
  let v := production p (3*n) b
  let d := 2^(j+3+3*w.length)*body v
  have a : release j (b::w)+u=release (j+3) w := by
    have := (waitGap j b w).1
    unfold u;omega
  constructor
  · rintro ⟨r,s,g,f,rfl,h⟩
    have e := (pop q j b w z r).mp g
    rw [relative q z,e] at f
    rw [←Nat.add_assoc,e]
    exact ⟨(extended q z ..).mp f,h⟩
  rintro ⟨g,h⟩
  have y : push q (j+3+3*w.length) (q.row (release (j+3) w)) v d :=
    (pushed q z ..).mpr rfl
  have x : release (j+3) w+d=release (j+3) (w++production p (3*n) b) :=
    (extended q z ..).mp y
  exact ⟨u,d,(pop q j b w z _).mpr a,by rw [relative q z,a];exact y,by omega,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
