import Rule30.PentaTollSwiftUniversal
import Rule30.PentaTollEyeLatchRegisters
import Rule30.PentaTollPeriod

/-! An autonomous stationary FIFO with two independent bits. Its
four Swift slots emit three copies of A, one copy of B, then two
empty words. Protected Toll turns keep the two bits in the packet.
The intermediate addresses give each input exactly two plate hits
in eight turns. Only the intervals distinguish acceptance. -/
namespace Rule30.Penta.Toll.Swift.Ring
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Chart (Pair)
set_option Elab.async false

def header (k : Nat) : Key :=
  if k%8=0 ∨ k%8=1 ∨ k%8=3 then .burst else .drop

/-- Each phase uses an involution on (B,A). During the two empty
slots this changes the alarm times without lighting any output tap. -/
def assign (k : Nat) (p : Pair) : Pair :=
  if k%8=2 ∨ k%8=3 then (p.2,p.1)
  else if k%8=4 ∨ k%8=6 then (!p.1,p.2)
  else if k%8=5 ∨ k%8=7 then (p.1,!p.2)
  else p

def packet (k : Nat) (p : Pair) := (header k).addr (assign k p)
def dest (k : Nat) (p : Pair) := packet (k+1) (assign k p)
def gear : Toll.Program := fun k => (header k).slot (dest k)
def states (a b : Bool) (k : Nat) := packet k (b,a)

theorem undo (k : Nat) (p : Pair) : assign k (assign k p)=p := by
  unfold assign
  split
  · rfl
  split
  · simp
  split <;> simp

theorem repeats : Toll.Repeats gear 0 8 := by
  refine ⟨by decide,?_⟩
  intro i _
  have g : dest (i+8)=dest i := by
    funext q
    simp only [dest,packet,header,assign,show (i+8)%8=i%8 by omega,
      show (i+8+1)%8=(i+1)%8 by omega]
  rw [gear,gear,g,header,header,show (i+8)%8=i%8 by omega]

theorem carries (a b : Bool) : Toll.Runs gear 0 (states a b) := by
  intro k
  have e : dest k (assign k (b,a))=states a b (k+1) := by rw [dest,undo];rfl
  rw [Nat.zero_add,←e]
  intro x y h
  exact (header k).carries (dest k) (assign k (b,a)) h

variable {x : Row} {a b : Bool}

def Ready (x : Row) (a b : Bool) := Toll.Ready x gear 0 (states a b 0)

theorem Ready.atTurn (h : Ready x a b) (k : Nat) :
    Toll.Ready (run x (period*k)) gear k (states a b k) := by
  have r := Toll.Ready.after h (carries a b) k
  rwa [Nat.zero_add] at r

theorem chart (k : Nat) (p : Pair) : (header k).addr p=Eye.state p.1 p.2 := by
  rw [header]
  split <;> rfl

theorem Ready.data (h : Ready x a b) (k : Nat) :
    run x (period*k) 4=(assign k (b,a)).2 ∧ run x (period*k) 5=(assign k (b,a)).1 := by
  have r := h.atTurn k
  rw [states,packet,chart] at r
  have f := EyeLatch.read (q:=(assign k (b,a)).1) (b:=(assign k (b,a)).2) r
  exact ⟨f.1,f.2.1⟩

def lamp (a b : Bool) (k : Nat) :=
  if k%8=0 ∨ k%8=1 then a else if k%8=3 then b else false

theorem Ready.light (h : Ready x a b) (k : Nat) :
    run x (period*k+5) (-1)=lamp a b k ∧ run x (period*k+8) (-1)=lamp a b k := by
  have f := Key.lamps (k:=header k) (d:=dest k) (p:=assign k (b,a))
    (y:=gate (Toll.flight (Toll.supply gear (k+1)))) (h.atTurn k).installed
  rw [run_add,run_add x (period*k) 8]
  have p : (header k).early (assign k (b,a))=lamp a b k ∧
      (header k).late (assign k (b,a))=lamp a b k := by
    have d := Nat.mod_lt k (show 0<8 by decide)
    unfold header assign lamp
    generalize k%8=m at d ⊢
    rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact ⟨f.1.trans p.1,f.2.trans p.2⟩

end Rule30.Penta.Toll.Swift.Ring
