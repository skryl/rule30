import Rule30.WatchHeadCanalPacket

/-! Two first-arrival times differ by 13 ticks. A gate is a
fixed intervention schedule used on diagnostic copies. The wire
gate performs no intervention. Incoming time is measured from
the second possible arrival at the upstream station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
open Packet

inductive Gate where
  | wire | early | late | invert | clear | mirror
deriving DecidableEq

def out : Gate → Bool → Bool
  | .wire,a => a
  | .early,_ | .clear,_ => false
  | .late,_ => true
  | .invert,a | .mirror,a => !a

theorem complete (f : Bool → Bool) : ∃g,∀a,out g a=f a := by
  cases h : f false <;> cases q : f true
  · exact ⟨.early,fun a => by cases a <;> simp [out,h,q]⟩
  · exact ⟨.wire,fun a => by cases a <;> simp [out,h,q]⟩
  · exact ⟨.invert,fun a => by cases a <;> simp [out,h,q]⟩
  exact ⟨.late,fun a => by cases a <;> simp [out,h,q]⟩

def due (a : Bool) := 116+13*a.toNat

/- Sites are numbered from one site east of the downstream station.
Zero as a control code means no change. The selected contacts are
independent of the entering data and are always lowered. -/
def port : Gate → Nat → Nat
  | .invert,0 => 29
  | .invert,3 => 27
  | .early,3 => 34
  | .late,27 => 23
  | .clear,13 | .mirror,13 => 35
  | .clear,32 => 33
  | .mirror,39 => 24
  | .clear,46 | .mirror,46 => 16
  | _,_ => 0

def probe (g : Gate) (a : Bool) (t : Nat) : Nat × Bool :=
  match g,t with
  | .wire,3 | .early,3 => (34,a)
  | .wire,27 | .late,27 => (23,!a)
  | .invert,0 => (29,true)
  | .invert,3 => (27,true)
  | .clear,13 | .mirror,13 => (35,true)
  | .clear,32 => (33,true)
  | .mirror,39 => (24,!a)
  | .clear,46 | .mirror,46 => (16,true)
  | _,_ => (0,false)

def low (x : Row) (b : Int) (j : Nat) : Row := fun i =>
  if j≠0 ∧ i=b+1+↑j then false else x i

def sees (x : Row) (b : Int) (g : Gate) (a : Bool) (t : Nat) :=
  let p := probe g a t
  p.1≠0 → x (b+1+↑p.1)=p.2

def follows (y : Nat → Row) (b : Int) (g : Gate) :=
  ∀i<129,y (i+1)=step (low (y i) b (port g i))

theorem free (g : Gate) {t : Nat} (l : 46<t) : port g t=0 := by
  unfold port
  split <;> first | omega | rfl

theorem plain (x : Row) (b : Int) : low x b 0=x := by
  funext i
  simp [low]

def erase (z j : Nat) := if j≠0 ∧ z.testBit j=true then z ^^^ 2^j else z

theorem erased (z j i : Nat) : (erase z j).testBit i=
    if j≠0 ∧ i=j then false else z.testBit i := by
  unfold erase
  split
  · rename_i c
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases h : i=j
    · simp [h,c.1,c.2]
    simp [h,Ne.symm h]
  rename_i c
  by_cases h : j≠0 ∧ i=j
  · obtain ⟨a,rfl⟩ := h
    simp [a,Bool.eq_false_iff.mpr (fun q => c ⟨a,q⟩)]
  simp [h]

def cleared (d : Stage) (j : Nat) : Stage := {d with bits := erase d.bits j}

def admits (d : Stage) (g : Gate) (a : Bool) (t : Nat) :=
  let j := port g t
  let p := probe g a t
  d.free.all fun v =>
    ((cleared d j).val v == erase (d.val v) j) &&
    (p.1 == 0 || (decide (p.1<d.width) && ((d.val v).testBit p.1 == p.2)))

variable {b : Int} {x : Row} {d : Stage} {a : Bool} {g : Gate} {t : Nat}

theorem touch (l : Lower x b (12+t)) (h : d.holds x b) (c : admits d g a t=true) :
    sees x b g a t ∧ Lower (low x b (port g t)) b (12+t) ∧
    (cleared d (port g t)).holds (low x b (port g t)) b := by
  obtain ⟨v,hv,u⟩ := h
  rw [admits,List.all_eq_true] at c
  have e := c v hv
  rw [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,beq_iff_eq,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  refine ⟨?_,?_,v,hv,?_⟩
  · intro f
    have k := e.2.resolve_left f
    exact (u _ k.1).symm.trans k.2
  · intro i
    rw [low,if_neg (by omega),l]
  intro i hi
  rw [e.1,erased,low,u _ hi]
  simp only [show b+1+↑i=b+1+↑(port g t) ↔ i=port g t by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
