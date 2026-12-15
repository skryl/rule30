import Rule30.CompassBellSyncLift

/-!
The translation shifts all colours by the same residue. Only the
parities of the two slots are needed for the sampling delay. Read
the actual head and the NOR during a single strobe interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open Plan (Target)
open Pulse (Word)
open HeadPilot (q live)
open Ruler (frame)

def tint (z : Nat) (o : Bool) := (sign o*(Duet.cap z*64))%13

def vacant (v : Nat) (o : Bool) (x : Row) :=
  decide (HeadPilot.marker x=(v+sign o)%13)

def wait (z : Nat) (o e : Bool) := (26-(6*(tint z e+sign o))%26)%26
def view (z : Nat) (o e : Bool) (x : Row) := frame x (wait z o e)
def bit (z : Nat) (o e : Bool) (x : Row) := view z o e x 15
def sample (z : Nat) (o e : Bool) (x : Row) := gate (view z o e x)

def rowAt (p : Target) (z j : Nat) (w : Word) :=
  live (base z (j+w.length)+age p z j w)

theorem residueBase (z k : Nat) : base z k%13=tint z (odd k) := by
  rw [base,Heads.edge,Nat.mul_assoc,tint]
  conv => lhs;rw [Nat.mul_mod,alternates]
  conv => rhs;rw [Nat.mul_mod]
  rw [show sign (odd k)%13=sign (odd k) by cases odd k <;> rfl]

theorem vacancy (p : Target) (z j r : Nat) (w : Word) :
    vacant (r%13) (odd j) (live (r+age p z j w))=w.isEmpty := by
  have e := Heads.vacancy p z j w
  rw [Heads.vacant,Duet.delayed,HeadPilot.read] at e
  rw [vacant,HeadPilot.read,age,←e,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  have h : sign (odd j)<13 := by cases odd j <;> decide
  omega

theorem empty (p : Target) (z j : Nat) (w : Word) :
    vacant (tint z (odd (j+w.length))) (odd j) (rowAt p z j w)=w.isEmpty := by
  rw [rowAt,←residueBase,vacancy]

theorem short (z : Nat) (o e : Bool) : wait z o e+1<32 := by
  unfold wait
  omega

theorem resume (z : Nat) (o e : Bool) (x : Row) :
    frame (frame (view z o e x) 1) (31-wait z o e)=q.after x 1 := by
  rw [view,←Ruler.add,←Ruler.add,
    show wait z o e+(1+(31-wait z o e))=32 by have := short z o e;omega]
  rfl

theorem physical (z : Nat) (o e : Bool) (x : Row) (t : Nat) :
    sample z o e (q.after x t)=atTime x (32*t+wait z o e) := by
  change gate (frame (frame x (32*t)) (wait z o e))=_
  rw [←Ruler.add,Bell.physical]

theorem upper (z j k s : Nat) (i : Int) (h : 0≤i) :
    view z (odd j) (odd k) (live (base z k+(s+unit j))) i=live s i := by
  have e := residueBase z k
  have u := alternates j
  have d : (32*(base z k+(s+unit j))+1+wait z (odd j) (odd k))%26=(32*s+1)%26 := by
    unfold wait
    omega
  rw [view,live,←Ruler.add,live,HeadPilot.mod26 _ _ h,d,←HeadPilot.mod26 _ _ h]

theorem head (p : Target) (z j : Nat) (b : Bool) (w : Word) :
    bit z (odd j) (odd (j+(b::w).length)) (rowAt p z j (b::w))=b := by
  rw [bit,rowAt,age,upper _ _ _ _ _ (by decide)]
  exact Bell.head ..

theorem mark (p : Target) (z j : Nat) (w : Word) :
    sample z (odd j) (odd (j+w.length)) (rowAt p z j w)=true ↔
      phase p j=p.mark ∧ w.head?=some true := by
  have g : Display (view z (odd j) (odd (j+w.length)) (rowAt p z j w)) (armed p j) w.head? := by
    unfold Display
    simp only [rowAt,age]
    rw [upper _ _ _ _ 2 (by decide),upper _ _ _ _ 4 (by decide),
      upper _ _ _ _ 15 (by decide),upper _ _ _ _ 29 (by decide),
      upper _ _ _ _ 24 (by decide),upper _ _ _ _ 9 (by decide),
      upper _ _ _ _ 10 (by decide),upper _ _ _ _ 11 (by decide)]
    exact display ..
  rw [sample,evaluate g,armed,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
