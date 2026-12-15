import Rule30.CompassGrowthCounterStoredLift

/-!
A uniform row reader. The high digit of the elapsed geometry is
available before the table size is known. Decode the size and
table, then reconstruct the active unary marker and the gate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored

structure Job where
  k : Nat
  table : Program k
  config : State k

def dispatch {α : Type} (v : Window) (f : ∀ k, Program k → α) :=
  consult (header 0 (v.width-2)).label f

def report (v : Window) :=
  dispatch v fun k p => Job.mk k p (load k (Table.report (program p) v))

def relay (v : Window) :=
  dispatch v fun k p => Job.mk k p (load k (Table.relay (program p) v))

def port (v : Window) := dispatch v fun _ p => Table.port (program p) v
def bit (v : Window) := v.data (port v)
def alarm (v : Window) := dispatch v fun _ p => Table.alarm (program p) v
def accepts (v : Window) := dispatch v fun _ p => Fast.accepts (program p) v
def jump (v : Window) := dispatch v fun _ p => Fast.jump (program p) v

def set (u : Window) (b : Bool) : Window :=
  ⟨replace (post u).data (port (post u)) b,(post u).bound⟩

def move (v : Window) : Window :=
  ⟨Ruler.frame v.data (jump v),v.width+2*jump v⟩

def cost (u : Window) := 1+jump (post u)
def follow (u : Window) := move (post u)

def Live {k : Nat} (p : Program k) (c : State k) (u : Window) :=
  Holds (program p) (save p c) u

variable {k : Nat} {p : Program k} {c : State k} {u : Window}

theorem Live.lookup (h : Live p c u) (b : Bool)
    {α : Type} (f : ∀ j, Program j → α) :
    dispatch (setBit (program p) u b) f=f k p := by
  have e := Holds.recovered h b
  obtain ⟨_,g⟩ := h
  rw [dispatch,e.1,Nat.add_sub_cancel]
  apply Stored.lookup p c.pc
  exact congrArg Fin.val g.pc

theorem Live.access (h : Live p c u) {α : Type} (f : ∀ j, Program j → α) :
    dispatch (post u) f=f k p := by
  have e := h.lookup (signal (program p) u) f
  rwa [unchanged] at e

theorem Live.signal (h : Live p c u) : bit (post u)=Table.signal (program p) u := by
  rw [bit,port,h.access]
  have a := Holds.recovered h (Table.signal (program p) u)
  rw [unchanged] at a
  rw [a.2.1]
  rfl

theorem Live.setBit (h : Live p c u) (b : Bool) : set u b=Table.setBit (program p) u b := by
  rw [set,port,h.access]
  have a := Holds.recovered h (Table.signal (program p) u)
  rw [unchanged] at a
  rw [a.2.1]
  rfl

theorem Live.selected (h : Live p c u) (b : Bool) :
    let v := set u b
    report v=⟨k,p,c⟩ ∧ bit v=b ∧ relay v=⟨k,p,update p c b⟩ ∧
      (alarm v=true ↔ Two.stopped p c ∧ b=true) ∧
      0<jump v ∧ Live p (update p c b) (move v) := by
  obtain ⟨a,e,j,d,r,_⟩ := Holds.select h b
  have g := Fast.advanced (program p) _ a
  rw [r,same_update] at g
  rw [h.setBit]
  dsimp only
  rw [report,h.lookup,e,restored,bit,port,h.lookup,relay,h.lookup,r,same_update,restored,
    alarm,h.lookup,d,same_stop,move,jump,h.lookup]
  exact ⟨rfl,j,rfl,Iff.rfl,Fast.positive _ _ a,g⟩

theorem Live.observe (h : Live p c u) :
    let v := post u
    report v=⟨k,p,c⟩ ∧ bit v=expected p c ∧ relay v=⟨k,p,Two.step p c⟩ ∧
      (alarm v=true ↔ Two.stopped p c) ∧
      0<jump v ∧ Live p (Two.step p c) (move v) := by
  have g := h.selected (Table.signal (program p) u)
  rw [h.setBit,unchanged,Holds.written h,same_expected,actual] at g
  obtain ⟨r,b,y,z,t⟩ := g
  refine ⟨r,b,y,?_,t⟩
  rw [z]
  exact ⟨And.left,fun d => ⟨d,by simp [expected,show p c.pc=.halt from d,branch]⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
