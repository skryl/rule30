import Rule30.QueueDialCursorPrime

/-! A finite rotating program selects an appendant using the order of two scans. The front and rear positions carry the changing extent. -/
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
def stepSlot (p : CTS.Program) (i : Fin p.size) : Fin p.size :=
  ⟨(i.val+1)%p.size,Nat.mod_lt _ p.positive⟩

def slot (p : CTS.Program) : Nat → Fin p.size
  | 0 => ⟨0,p.positive⟩
  | n+1 => stepSlot p (slot p n)

def move (cap h r : Int) (x base : Row) (rule : Word) (t : Nat) (h' r' : Int) :=
  ∃u d b,pop cap h x base u h' b ∧
    push cap r (frame x u) (if b then rule else []) d r' ∧ t=u+d

theorem position (p : CTS.Program) (n : Nat) : slot p n=phase p (3*n) := by
  induction n with
  | zero => apply Fin.ext;simp [slot,phase]
  | succ n ih =>
    rw [slot,ih]
    apply Fin.ext
    simp only [stepSlot,phase,show 3*n/3=n by omega,show 3*(n+1)/3=n+1 by omega,
      Nat.mod_add_mod]

variable (q : Clock) (z : q.P=1)
include z

theorem extension (j : Nat) (w v : Word) (t : Nat) (i : Int) :
    push q.d (q.tap (j+3*w.length)) (q.row (release (j+1) w)) v t i ↔
      release (j+1) w+t=release (j+1) (w++v) ∧ i=q.tap (j+3*(w++v).length) := by
  rw [pushed q z,List.length_append,Nat.mul_add 3,←Nat.add_assoc,
    show j+3*w.length+1=j+1+3*w.length by omega]
  apply and_congr_left
  intro _
  rw [release,release,Queue.append,Nat.add_right_comm (body w),Nat.mul_add (2^(j+1)) (body w+2),
    Nat.pow_add _ (j+1),←Nat.mul_assoc]
  exact (Nat.add_left_cancel_iff ..).symm

theorem moved (p : CTS.Program) (n j : Nat) (b : Bool) (w : Word) (t : Nat) (h r : Int) :
    let a := release (j+1) (b::w)
    let v := w++production p (3*n) b
    move q.d (q.tap j) (q.tap (j+3*(b::w).length)) (q.row a) q.x
        (p.rules (slot p n)) t h r ↔
      a+t=release (j+4) v ∧ h=q.tap (j+3) ∧ r=q.tap (j+3+3*v.length) := by
  intro a v
  have e : j+3*(b::w).length=j+3+3*w.length := by rw [List.length_cons];omega
  rw [position,e]
  constructor
  · rintro ⟨u,d,c,g,f,rfl⟩
    obtain ⟨l,rfl,rfl⟩ := (deleted q z j b w ..).mp g
    rw [Gong.relative q z,show a+u=release (j+4) w from l] at f
    have y := (extension q z (j+3) w _ _ _).mp f
    rw [←Nat.add_assoc,show a+u=release (j+4) w from l]
    exact ⟨y.1,rfl,y.2⟩
  rintro ⟨l,rfl,g⟩
  let u := release (j+4) w-a
  let d := 2^(j+3+3*w.length+1)*body (production p (3*n) b)
  have f : a+u=release (j+4) w := by
    have y : a+2^(j+1)*6<release (j+4) w := spare j b w
    unfold u;omega
  have x : push q.d (q.tap (j+3+3*w.length)) (q.row (release (j+4) w))
      (production p (3*n) b) d r := by
    rw [pushed q z]
    exact ⟨rfl,by rw [g];unfold v;simp only [List.length_append,Nat.mul_add 3,Nat.add_assoc]⟩
  have s : release (j+4) w+d=release (j+4) v := ((extension q z (j+3) w _ _ _).mp x).1
  exact ⟨u,d,b,(deleted q z j b w ..).mpr ⟨f,rfl,rfl⟩,by rw [Gong.relative q z,f];exact x,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
