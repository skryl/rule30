import Rule30.TwoSixValveRelayWorld

/-!
At a stored contact, read that same stationary site after one
or two ticks. The delay and polarity depend only on the three
surrounding cells. The measurement therefore distinguishes the
two futures at a common site and common time.
-/
namespace Rule30.Two.Six.Valve.Echo
open Relay (Port touch)

def delay (x : Row) (j : Int) := if x (j+1) then 2 else 1
def mask (x : Row) (j : Int) :=
  if x (j+1) then x (j-2) ^^ (!x (j-1)) else x (j-1)

theorem bounds (x : Row) (j : Int) : 1≤delay x j ∧ delay x j≤2 := by
  unfold delay;split <;> decide

theorem local_sample (x : Row) (j : Int) :
    run x (delay x j) j=(mask x j ^^ x j) := by
  have t : ∀ a b c d e : Bool, d=true →
      localRule (localRule a b c) (localRule b c d) (localRule c d e)=
        ((a ^^ (!b)) ^^ c) := by decide
  cases h : x (j+1) with
  | false => simp [delay,mask,h,run,Rule30.step,localRule]
  | true =>
    rw [delay,if_pos h,mask,if_pos h]
    simp only [run,Rule30.step,show j-1-1=j-2 by omega,
      show j-1+1=j by omega,show j+1-1=j by omega]
    exact t _ _ _ _ _ h

theorem common {x y : Row} {j : Int} (g : ∀ k, k≠j → x k=y k) :
    delay x j=delay y j ∧ mask x j=mask y j := by
  simp only [delay,mask,g _ (by omega : j+1≠j),g _ (by omega : j-1≠j),
    g _ (by omega : j-2≠j),and_self]

def place (p : Port) := p.row.tap p.start
def time (p : Port) := delay p.row.row (place p)
def polarity (p : Port) := mask p.row.row (place p)
def sample (p : Port) (e : Bool) := run (p.input e).row (time p) (place p)
def read (p : Port) (e : Bool) := polarity p ^^ sample p e

theorem control (p : Port) (e : Bool) :
    delay (p.input e).row (place p)=time p ∧ mask (p.input e).row (place p)=polarity p := by
  apply common
  intro k l
  cases e
  · rfl
  · simp only [Port.input,if_true,touch,force,if_neg (show ¬k=p.row.tap p.start from l)]

theorem output (p : Port) (e : Bool) : read p e=(p.row.read p.start ^^ e) := by
  obtain ⟨a,b⟩ := control p e
  rw [read,sample,←a,local_sample,b]
  have z : (p.input e).row (place p)=(p.row.read p.start ^^ e) := by
    cases e <;> simp [Port.input,place,touch,force,Ray.Field.Board.read]
  rw [z]
  exact (show ∀ a b : Bool, (a ^^ (a ^^ b))=b by decide) _ _

theorem distinct (p : Port) : sample p true≠sample p false := by
  intro e
  have a : read p true=read p false := by rw [read,read,e]
  rw [output,output] at a
  cases t : p.row.read p.start <;> simp [t] at a

end Rule30.Two.Six.Valve.Echo
