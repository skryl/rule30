import Rule30.QueueDialSwingPush

/-! Equivalence with the two-cursor trajectory at every command, using only the initial template in all comparisons. -/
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
def path (p : CTS.Program) (cap : Int) (x : Row) (j : Nat) (w : Word) :
    Nat → Nat → Int → Int → Prop
  | 0,t,h,r => boot cap x j w t h r
  | n+1,t,h,r =>
    ∃u d i k,path p cap x j w n u i k ∧
      move cap i k (frame x u) x (p.rules (Cursor.slot p n)) d h r ∧ t=u+d

def report (p : CTS.Program) (cap : Int) (x : Row) (j : Nat) (w : Word) (n : Nat) :=
  ∃t h r d i,path p cap x j w n t h r ∧ Cursor.read cap h (frame x t) x d i true

variable (p : CTS.Program) (q : Clock) (j : Nat) (w : Word)

theorem samePath (z : q.P=1) (live : ∀i,flow p w i≠[]) (n t : Nat) (h r : Int) :
    path p q.d q.x j w n t h r ↔ Cursor.path p q.d q.x j w n t h r := by
  induction n generalizing t h r with
  | zero => rw [path,Cursor.path,sameBoot q z]
  | succ n ih =>
    rw [path,Cursor.path]
    refine exists_congr fun u => exists_congr fun d => exists_congr fun i => exists_congr fun k => ?_
    rw [ih]
    apply and_congr_right
    intro g
    obtain ⟨rfl,rfl,rfl⟩ := (Cursor.route p q j w z live ..).mp g
    rw [Cursor.frameEq q z,Cursor.time]
    cases e : flow p w n with
    | nil => exact False.elim (live n e)
    | cons b v => exact and_congr (sameMove q z _ b v ..) Iff.rfl

theorem physical (live : ∀i,flow p w i≠[]) (n t : Nat) (h r : Int) :
    let i := Cursor.initial p w
    let x := Cursor.root p w
    path p (Portico.cap p w) x i w n t h r ↔ Cursor.path p (Portico.cap p w) x i w n t h r := by
  rw [Cursor.literal];exact samePath p (unitClock p w) _ _ rfl live ..

theorem result (live : ∀i,flow p w i≠[]) (n : Nat) :
    report p (Portico.cap p w) (Cursor.root p w) (Cursor.initial p w) w n ↔
    (flow p w n).head?=some true := by
  rw [←Cursor.result _ _ live]
  exact exists_congr fun t => exists_congr fun h => exists_congr fun r => exists_congr fun d =>
    exists_congr fun i => and_congr (physical p w live ..) Iff.rfl

theorem stored (z : q.P=1) (d a u v f s : Nat) (small : a<P d)
    (c : crossings q.d (q.tap d) (q.row a) q.x u v f s) : marker u v= -(a:Int) := by
  obtain ⟨⟨l,p,k,e⟩,rfl,rfl,rfl⟩ := (series q z d a ..).mp c
  have m : k<2 := by
    apply Nat.lt_of_mul_lt_mul_left (show P d*k<P d*2 by omega)
  have h : k=1 := by
    by_cases b : k=0
    · rw [b,Nat.mul_zero] at e;omega
    omega
  rw [h,Nat.mul_one] at e;rw [offset];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
