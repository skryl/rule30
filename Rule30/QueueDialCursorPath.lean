import Rule30.QueueDialCursorCycle

/-! The path uses two physical cursors and a finite program phase. Its binary command index counts transitions in the proof. -/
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
def path (p : CTS.Program) (cap : Int) (x : Row) (j : Nat) (w : Word) :
    Nat → Nat → Int → Int → Prop
  | 0,t,h,r => boot cap x j w t h r
  | n+1,t,h,r =>
    ∃u d i k,path p cap x j w n u i k ∧
      move cap i k (frame x u) x (p.rules (slot p n)) d h r ∧ t=u+d

def report (p : CTS.Program) (cap : Int) (x : Row) (j : Nat) (w : Word) (n : Nat) :=
  ∃t h r d i,path p cap x j w n t h r ∧ read cap h (frame x t) x d i true

variable (p : CTS.Program) (q : Clock) (j : Nat) (w : Word)

def time (n : Nat) := release (j+3*n+1) (flow p w n)

theorem age (n : Nat) : time p j w n=Gong.age p (j+1) w n := by
  rw [time,Gong.age,show j+3*n+1=j+1+3*n by omega]

theorem empty : q.tap j=q.tap (j+3*w.length) ↔ w=[] := by
  cases w with
  | nil => simp
  | cons b v =>
    have g := q.decreasing (show j<j+3*(b::v).length by simp)
    simp only [List.cons_ne_nil,iff_false];omega

variable (z : q.P=1) (live : ∀i,flow p w i≠[])
include z live

theorem route (n t : Nat) (h r : Int) :
    path p q.d q.x j w n t h r ↔
      t=time p j w n ∧ h=q.tap (j+3*n) ∧ r=q.tap (j+3*n+3*(flow p w n).length) := by
  induction n generalizing t h r with
  | zero => rw [path,loaded q z];rfl
  | succ n ih =>
    obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
      cases e : flow p w n with
      | nil => exact False.elim (live n e)
      | cons b v => exact ⟨b,v,rfl⟩
    have advance (d : Nat) :
        move q.d (q.tap (j+3*n)) (q.tap (j+3*n+3*(flow p w n).length))
          (frame q.x (time p j w n)) q.x (p.rules (slot p n)) d h r ↔
          time p j w n+d=time p j w (n+1) ∧ h=q.tap (j+3*(n+1)) ∧
          r=q.tap (j+3*(n+1)+3*(flow p w (n+1)).length) := by
      rw [time,time,y,ForwardLoom.Spur.Walker.symbols p w n b v y,frameEq q z,Nat.mul_succ,
        ←Nat.add_assoc j (3*n)]
      exact moved q z p n _ b v d h r
    rw [path]
    constructor
    · rintro ⟨u,d,i,k,g,f,a⟩
      obtain ⟨rfl,rfl,rfl⟩ := (ih ..).mp g
      obtain ⟨b',v'⟩ := (advance d).mp f
      exact ⟨a.trans b',v'⟩
    rintro ⟨a,s,e⟩
    have l : time p j w n<time p j w (n+1) := by
      rw [age,age];exact Gong.rises _ _ _ _ (live n)
    obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
    exact ⟨_,d,_,_,(ih ..).mpr ⟨rfl,rfl,rfl⟩,(advance d).mpr ⟨f.symm,s,e⟩,a.trans f⟩

theorem hears (n : Nat) :
    report p q.d q.x j w n ↔ (flow p w n).head?=some true := by
  have a (t : Nat) (i : Int) :
      read q.d (q.tap (j+3*n)) (frame q.x (time p j w n)) q.x t i true ↔
        t=2^(j+3*n+1)*6 ∧ i=q.tap (j+3*n+3) ∧ (flow p w n).head?=some true := by
    rw [time,frameEq q z]
    cases y : flow p w n with
    | nil => exact False.elim (live n y)
    | cons b v => rw [observed q z];simp [eq_comm]
  constructor
  · rintro ⟨t,h,r,d,i,g,f⟩
    obtain ⟨rfl,rfl,rfl⟩ := (route p q j w z live ..).mp g
    exact ((a ..).mp f).2.2
  intro l
  exact ⟨_,_,_,_,_,(route p q j w z live ..).mpr ⟨rfl,rfl,rfl⟩,(a ..).mpr ⟨rfl,rfl,l⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
