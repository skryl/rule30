import Rule30.PentaTollEastStrikeGridFifoSerialShuttle

/-! A finite cyclic program with one 8+d bit header. Each old word
has the form packet, clock, tag-letter pairs, delimiter, history.
Only the packet and the data determine halting. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 700

structure Table where
  d : Nat
  ops : List Op
  positive : 0<ops.length
  fits : ops.length≤2^d

def fire : List Op → Word → Word
  | [],w => w
  | op::v,w => fire v (act op w)

theorem join (u v : List Op) (w : Word) : fire (u++v) w=fire v (fire u w) := by
  induction u generalizing w with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,fire,fire,ih]

namespace Table
variable (p : Table)

def index (q : Nat) := q%p.ops.length
def cell (q : Nat) := p.ops[q]?.getD none
def enter (u : Word) :=
  let q := Dispatch.number (u.drop 8)
  runOp p.d (p.index (q+1)) (p.cell q)
def machine := Dispatch.inspect (8+p.d) p.enter
def encode (w : Word) := text p.d 0 w [true]
def Good (v : Word) := ∃q w h,q<p.ops.length ∧ v=text p.d q w h

theorem width : p.machine.memory.width≤11+2*(8+p.d) := by
  apply Dispatch.width
  intro w
  exact bound _ _ _

theorem lt (q : Nat) : p.index q<p.ops.length := Nat.mod_lt _ p.positive

theorem next (q : Nat) (w h : Word) (l : q<p.ops.length) :
    p.machine.step (text p.d q w h)=text p.d (p.index (q+1)) (act (p.cell q) w)
      (trace (p.cell q) w.head?++h) := by
  rw [machine,text,Dispatch.select _ _ _ _ (sizeHeader _ _ _),enter]
  rw [read _ _ _ (Nat.lt_of_lt_of_le l p.fits),doneOp]

theorem valid (w : Word) : p.Good (p.encode w) := ⟨0,w,[true],p.positive,rfl⟩

theorem advance {v : Word} (a : p.Good v) :
    p.Good (p.machine.step v) ∧ (p.machine.step v).length=v.length+1572864 := by
  obtain ⟨q,w,h,l,rfl⟩ := a
  rw [p.next _ _ _ l]
  exact ⟨⟨_,_,_,p.lt _,rfl⟩,gain _ _ _ _ _ _⟩

theorem run (w : Word) (k : Nat) :
    p.Good (iterateSource p.machine.step (p.encode w) k) ∧
    (iterateSource p.machine.step (p.encode w) k).length=10+p.d+2*w.length+1572864*k := by
  induction k with
  | zero =>
    refine ⟨p.valid _,?_⟩
    change (text _ _ _ _).length=_
    rw [sizeText,List.length_cons,List.length_nil]
    omega
  | succ k ih =>
    rw [Tag.add,iterateSource,iterateSource]
    have z := p.advance ih.1
    exact ⟨z.1,by rw [z.2,ih.2,Nat.mul_succ,Nat.add_assoc]⟩

theorem persist {v : Word} (a : p.Good v) (e : halted v) (k : Nat) :
    halted (iterateSource p.machine.step v k) := by
  induction k generalizing v with
  | zero => exact e
  | succ k ih =>
    rw [iterateSource]
    apply ih (p.advance a).1
    obtain ⟨q,w,h,l,rfl⟩ := a
    rw [empty] at e
    rw [e,p.next _ _ _ l,empty]
    cases p.cell q <;> rfl

theorem piece (pre ops post : List Op) (w h : Word) (e : p.ops=pre++ops++post) :
    ∃g,iterateSource p.machine.step (text p.d (p.index pre.length) w h) ops.length=
      text p.d (p.index (pre.length+ops.length)) (fire ops w) g := by
  induction ops generalizing pre w h with
  | nil => exact ⟨h,rfl⟩
  | cons op ops ih =>
    have l : pre.length<p.ops.length := by
      rw [e,List.length_append,List.length_append,List.length_cons]
      omega
    have u : p.cell pre.length=op := by
      rw [cell,e,List.append_assoc,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    obtain ⟨g,r⟩ := ih (pre++[op]) (act op w) (trace op w.head?++h) (by
      rw [e,List.append_assoc,List.append_assoc,List.append_assoc];rfl)
    rw [List.length_append,List.length_cons,List.length_nil,
      show pre.length+(0+1)+ops.length=pre.length+(ops.length+1) by omega] at r
    rw [show p.index pre.length=pre.length from Nat.mod_eq_of_lt l,List.length_cons,
      iterateSource,p.next _ _ _ l,u,fire]
    exact ⟨g,r⟩

theorem turn (w h : Word) :
    ∃g,iterateSource p.machine.step (text p.d 0 w h) p.ops.length=
      text p.d 0 (fire p.ops w) g := by
  have u := p.piece [] p.ops [] w h (by simp)
  simpa only [List.length_nil,Nat.zero_add,index,Nat.zero_mod,Nat.mod_self] using u

end Table
end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
