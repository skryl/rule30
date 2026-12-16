import Rule30.QueueDialSwingMarker

/-! Replace every write in initialization and every live transition while preserving both cursor locations and the physical dates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (agrees seek first beats)
local notation "unitClock" => Portico.unit
def push (cap r : Int) (x base : Row) : Word → Nat → Int → Prop
  | [],t,i => t=0 ∧ i=r
  | b::v,t,i => ∃d s k,write cap r x base b d k ∧ push cap k (frame x d) base v s i ∧ t=d+s

def boot (cap : Int) (x : Row) (j : Nat) (w : Word) (t : Nat) (h r : Int) :=
  ∃u d,Cursor.ready cap x j u h ∧ push cap h (frame x u) x w d r ∧ t=u+d

def move (cap h r : Int) (x base : Row) (rule : Word) (t : Nat) (h' r' : Int) :=
  ∃u d b,Cursor.pop cap h x base u h' b ∧
    push cap r (frame x u) base (if b then rule else []) d r' ∧ t=u+d

theorem wider (d : Nat) : P (d+3)=P d*8 := by
  rw [P,P,show d+3+1=d+1+3 by omega,Nat.pow_add _ (d+1) 3]

theorem preserved (d a : Nat) (h : a≤2*P d) (b : Bool) :
    a+P d*(4+2*b.toNat)≤2*P (d+3) := by
  rw [wider]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

variable (q : Clock) (z : q.P=1)
include z

theorem samePush (d a : Nat) (h : a≤2*P d) (v : Word) (t : Nat) (i : Int) :
    push q.d (q.tap d) (q.row a) q.x v t i ↔
      Cursor.push q.d (q.tap d) (q.row a) v t i := by
  induction v generalizing d a t with
  | nil => rw [push,Cursor.push]
  | cons b v ih =>
    rw [push,Cursor.push]
    refine exists_congr fun u => exists_congr fun s => exists_congr fun k => ?_
    rw [agreesWrite q z d a h]
    apply and_congr_right
    intro y
    obtain ⟨e,rfl⟩ := (Cursor.written q z ..).mp y
    rw [Gong.relative q z,e]
    exact and_congr (ih _ _ (preserved _ _ h b) _) Iff.rfl

theorem sameBoot (j : Nat) (w : Word) (t : Nat) (h r : Int) :
    boot q.d q.x j w t h r ↔ Cursor.boot q.d q.x j w t h r := by
  refine exists_congr fun u => exists_congr fun d => and_congr_right fun g => ?_
  obtain ⟨rfl,rfl⟩ := (Cursor.started q z ..).mp g
  have h : 2^(j+2)≤2*P j := by rw [P,Nat.pow_succ _ (j+1)];omega
  rw [Cursor.frameEq q z,samePush q z _ _ h]

theorem sameMove (j : Nat) (b : Bool) (v rule : Word) (t : Nat) (h r : Int) :
    let x := q.row (release (j+1) (b::v))
    let k := q.tap (j+3*(b::v).length)
    move q.d (q.tap j) k x q.x rule t h r ↔ Cursor.move q.d (q.tap j) k x q.x rule t h r := by
  dsimp only
  rw [move,Cursor.move]
  refine exists_congr fun u => exists_congr fun d => exists_congr fun c => and_congr_right fun g => ?_
  obtain ⟨e,rfl,rfl⟩ := (Cursor.deleted q z j b v ..).mp g
  rw [Gong.relative q z,e,show j+3*(c::v).length=j+3+3*v.length by rw [List.length_cons];omega]
  exact and_congr (samePush q z _ _ (bound (j+3) v) _ _ _) Iff.rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
