import Rule30.QueueDialCursorPop

/-! Four returns of the same physical interval expose the next rear cursor. A high takes two more returns before handing over. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
local notation "unitClock" => Portico.unit
def write (cap r : Int) (x : Row) (b : Bool) (t : Nat) (next : Int) :=
  ∃u v,beats cap r x x 4 u ∧ seek cap (frame x u) x next ∧
    beats cap r (frame x u) x (2*b.toNat) v ∧ t=u+v

def push (cap r : Int) (x : Row) : Word → Nat → Int → Prop
  | [],t,i => t=0 ∧ i=r
  | b::v,t,i => ∃d s k, write cap r x b d k ∧ push cap k (frame x d) v s i ∧ t=d+s

variable (q : Clock) (z : q.P=1)
include z

theorem written (d a : Nat) (b : Bool) (t : Nat) (i : Int) :
    write q.d (q.tap d) (q.row a) b t i ↔ t=2^(d+1)*(4+2*b.toNat) ∧ i=q.tap (d+3) := by
  let u := 2^(d+1)*4
  have s : (a+u)%2^(d+1)=a%2^(d+1) := Nat.add_mul_mod_self_left ..
  have g : seek q.d (frame (q.row a) u) (q.row a) i ↔ i=q.tap (d+3) := by
    have p : u=2^(d+3) := by
      rw [show d+3=d+1+2 by omega,Nat.pow_add _ (d+1) 2]
    rw [Gong.relative q z,p];exact found q _ (q.front ..) _
  simp only [write,repeats q z d a a _ _ rfl]
  rw [Nat.mul_add]
  constructor
  · rintro ⟨_,v,rfl,h,y,e⟩
    rw [Gong.relative q z] at y
    rw [(repeats q z d _ _ _ _ s).mp y] at e
    exact ⟨e,g.mp h⟩
  rintro ⟨e,h⟩
  exact ⟨u,_,rfl,g.mpr h,by rw [Gong.relative q z];exact (repeats q z d _ _ _ _ s).mpr rfl,e⟩

theorem pushed (d a : Nat) (v : Word) (t : Nat) (i : Int) :
    push q.d (q.tap d) (q.row a) v t i ↔
      t=2^(d+1)*body v ∧ i=q.tap (d+3*v.length) := by
  induction v generalizing d a t with
  | nil => simp [push,body]
  | cons b v ih =>
    rw [push,body,List.length_cons,Nat.mul_succ,
      show d+(3*v.length+3)=d+3+3*v.length by omega,Nat.mul_add (2^(d+1))]
    have g : 2^(d+1)*(8*body v)=2^(d+3+1)*body v := by
      rw [show d+3+1=d+1+3 by omega,Nat.pow_add _ (d+1) 3,Nat.mul_assoc]
    rw [g]
    constructor
    · rintro ⟨u,s,k,y,x,rfl⟩
      obtain ⟨e,rfl⟩ := (written q z ..).mp y
      rw [Gong.relative q z] at x
      obtain ⟨f,l⟩ := (ih ..).mp x
      exact ⟨by rw [e,f],l⟩
    rintro ⟨e,l⟩
    exact ⟨_,_,_,(written q z ..).mpr ⟨rfl,rfl⟩,
      by rw [Gong.relative q z];exact (ih ..).mpr ⟨rfl,l⟩,e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
