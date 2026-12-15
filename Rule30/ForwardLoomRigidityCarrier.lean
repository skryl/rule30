import Rule30.ForwardLoomRigiditySpan

/-! Explicit carrier bands and arbitrary starting positions. The
period-18 expression is the Lane rail in Queue Sentry coordinates. -/
namespace Rule30.ForwardLoom.Rigidity
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

inductive Carrier where
  | k18 | k20 | k28

namespace Carrier

def band : Carrier → Nat → Nat
  | k18,t => match t%3 with
    | 0 => 0x65716a7a3
    | 1 => 0x7a365716a
    | _ => 0x16a7a3657
  | k20,t => match t%5 with
    | 0 => 0x7b
    | 1 => 0x12
    | 2 => 0x7e
    | 3 => 0x7
    | _ => 0x13
  | k28,t => match t%4 with
    | 0 => 0x64fc18b
    | 1 => 0x7e0c5b2
    | 2 => 0x62d93f
    | _ => 0x16c9f83

def size : Carrier → Nat
  | k18 => 36
  | k20 => 8
  | k28 => 28

def clock : Carrier → Nat
  | k18 => 18
  | k20 => 20
  | k28 => 28

def form : Carrier → Nat → Family
  | k18,i => if i%2=0 then .first18 else .second18
  | k20,i => if i%2=0 then .first20 else .second20
  | k28,_ => .single28

def skew : Carrier → Nat → Nat
  | k18,i => 13*(i/2)
  | k20,i => 5*(i/2)
  | k28,i => 11*i

variable (c : Carrier)

def rail (t i : Nat) := (c.band t).testBit ((i+2*t)%c.size)
def pick (i : Nat) := c.form (i%c.size)
def offset (i : Nat) := c.skew (i%c.size)

theorem same {t u i j : Nat} (p : t%c.clock=u%c.clock) (h : i%c.size=j%c.size) :
    c.rail t i=c.rail u j := by
  have a : (i+2*t)%c.size=(j+2*u)%c.size := by
    cases c <;> simp only [size,clock] at * <;> omega
  rw [rail,rail,a]
  cases c
  · rw [band,band,show t%3=u%3 by simp only [clock] at p;omega]
  · rw [band,band,show t%5=u%5 by simp only [clock] at p;omega]
  rw [band,band,show t%4=u%4 by simp only [clock] at p;omega]

private theorem check : ∀ i : Fin c.size,∀ t : Fin c.clock,
    let s := c.form i.val
    let p := (c.skew i.val+t.val)%c.clock
    c.rail t.val i.val=s.lane.a.testBit p ∧
      c.rail t.val (i.val+1)=s.lane.b.testBit p ∧
      c.rail t.val (i.val+2)=s.output.testBit p := by
  cases c <;> decide +kernel

theorem length (i : Nat) : (c.pick i).lane.k=c.clock := by
  cases c <;> simp only [pick,form] <;> first | rfl | (split <;> rfl)

theorem columns (t i : Nat) :
    let s := c.pick i
    let p := (c.offset i+t)%s.lane.k
    c.rail t i=s.lane.a.testBit p ∧
      c.rail t (i+1)=s.lane.b.testBit p ∧ c.rail t (i+2)=s.output.testBit p := by
  dsimp only
  have d := c.check ⟨i%c.size,Nat.mod_lt _ (by cases c <;> decide)⟩
    ⟨t%c.clock,Nat.mod_lt _ (by cases c <;> decide)⟩
  dsimp only at d
  rw [Nat.add_mod_mod] at d
  rw [c.length,c.same (t:=t) (i:=i) (u:=t%c.clock) (j:=i%c.size) (by simp) (by simp),
    c.same (t:=t) (i:=i+1) (u:=t%c.clock) (j:=i%c.size+1) (by simp) (by rw [Nat.mod_add_mod]),
    c.same (t:=t) (i:=i+2) (u:=t%c.clock) (j:=i%c.size+2) (by simp) (by rw [Nat.mod_add_mod])]
  exact d

variable {x : Row} {j : Int} {i d start stop : Nat}

def Pair (x : Row) (j : Int) (i d t : Nat) :=
  frame x t j=c.rail (d+t) i ∧ frame x t (j+1)=c.rail (d+t) (i+1)

theorem pair (h : c.Pair x j i d start) :
    let r := (c.pick i).lane
    let p := (c.offset i+d+start)%r.k
    frame x start (j+2-2)=r.a.testBit p ∧ frame x start (j+2-1)=r.b.testBit p := by
  obtain ⟨a,b,_⟩ := c.columns (d+start) i
  dsimp only
  rw [show j+2-2=j by omega,show j+2-1=j+1 by omega,Nat.add_assoc]
  exact ⟨h.1.trans a,h.2.trans b⟩

theorem finite {q : Clock} (h : ∀t≥start,t≤stop → c.Pair q.x j i d t)
    (k : Nat) (l : j≤q.tap k) : stop<start+q.P*2^k+13+41*(q.tap k-j).toNat := by
  have z : Window q.x (j+2) (c.pick i).lane (c.offset i+d) start stop :=
    fun t b e => c.pair (h t b e)
  have v := (c.pick i).finite z k (by omega)
  rwa [show q.tap k+2-(j+2)=q.tap k-j by omega] at v

theorem noTap {q : Clock} (h : ∀t≥start,c.Pair q.x j i d t) (k : Nat) :
    q.tap k<j := by
  have z : Align q.x (j+2) (c.pick i).lane (c.offset i+d) start :=
    fun t b => c.pair (h t b)
  have v := (c.pick i).noTap z k
  omega

end Carrier
end Rule30.ForwardLoom.Rigidity
