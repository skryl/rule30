import Rule30.CouplerStripeSwitchRegisterRight

/-! Two independent records, each in two adjacent cells. The
program bit selects the old or the newly written value at output. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right advance start)

structure Record where
  p : Bool
  q : Bool
  fresh : Bool

def data (p q : Bool) := 2 + 12*p.toNat + 96*q.toNat

def word (r : Record) := data r.p r.q + (r.q ^^ r.fresh).toNat + 1792

def choose (r : Record) (b : Bool) := if b then r.p else r.q

def emit (r : Record) (b : Bool) := choose r b ^^ r.fresh

def left (r : Record) (b : Bool) := r.p ^^ b

def other (r : Record) (b : Bool) := r.q ^^ !b

def output (r : Record) (b : Bool) := data (left r b) (other r b) + (emit r b).toNat

theorem newAddress (r : Record) (b : Bool) (h : r.fresh=true) :
    emit r b=if b then left r b else other r b := by
  rw [emit,h,choose,left,other]
  cases b <;> simp

theorem width (r : Record) : word r < 2^11 := by
  cases r
  decide +revert +kernel

theorem layout (r : Record) :
    (word r).testBit 0=(r.q ^^ r.fresh) ∧
    (word r).testBit 1=true ∧
    (word r).testBit 2=r.p ∧ (word r).testBit 3=r.p ∧
    (word r).testBit 4=false ∧
    (word r).testBit 5=r.q ∧ (word r).testBit 6=r.q ∧
    (word r).testBit 7=false ∧
    (word r).testBit 8=true ∧ (word r).testBit 9=true ∧
    (word r).testBit 10=true := by
  cases r
  decide +revert +kernel

theorem result (r : Record) (b : Bool) :
    (output r b).testBit 0=emit r b ∧ (output r b).testBit 1=true ∧
    (output r b).testBit 2=left r b ∧ (output r b).testBit 3=left r b ∧
    (output r b).testBit 4=false ∧
    (output r b).testBit 5=other r b ∧ (output r b).testBit 6=other r b := by
  cases r
  decide +revert +kernel

def delay (n : Nat) := 64*(n+1)
def port (i : Int) (n : Nat) := i+2*↑(delay n)

theorem large (n : Nat) : 64≤delay n := by unfold delay;omega

def Command (x : Row) (i : Int) (b : Bool) := x i=b ∧ x (i+1)=true

def Window (x : Row) (i : Int) (p q : Bool) :=
  x (i+2)=p ∧ x (i+3)=p ∧ x (i+4)=false ∧ x (i+5)=q ∧ x (i+6)=q

def Loaded (x : Row) (i : Int) (n : Nat) (r : Record) :=
  ∀k : Nat,k<2*delay n → x (i+↑k)=(word r).testBit k

structure Ready (x : Row) (i : Int) (n : Nat) (r : Record) (b : Bool) : Prop where
  loaded : Loaded x i n r
  command : Command x (port i n) b

theorem Loaded.literal {x : Row} {i : Int} {n : Nat} {r : Record} (h : Loaded x i n r) :
    Window x i r.p r.q := by
  have e := large n
  have w := (layout r).2.2
  exact ⟨(h 2 (by omega)).trans w.1,(h 3 (by omega)).trans w.2.1,
    (h 4 (by omega)).trans w.2.2.1,(h 5 (by omega)).trans w.2.2.2.1,
    (h 6 (by omega)).trans w.2.2.2.2.1⟩

end Rule30.WriteChain.Select
