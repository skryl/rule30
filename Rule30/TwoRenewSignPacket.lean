import Rule30.TwoRenewSignHead
import Rule30.TwoRenewCompareDecode

/-!
The first-common-zero latch steers a signed step on an arbitrary
fresh operand. A packet recoding and the guarded adapter take 28
ticks together. No operand or predicted command enters the recoding.
-/
namespace Rule30.Two.Renewal.Sign
open Feedback.Five (Device State packet)
open Feedback.Five.OutPort (encode send)
open Feedback.Control
open Recurrent (frame translate)
open Routing.Op (LeftEq)

structure Query where
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

namespace Query

def program (q : Query) := Compare.search q.a q.b q.x q.y
def accept (q : Query) := decide (q.program.action 4=0)
def halts (q : Query) := Halts (Two.step Source.table) (stopped Source.table)
  (Source.start q.a q.b q.x q.y)

theorem accepted (q : Query) : q.accept=true ↔ q.halts := by
  rw [accept,decide_eq_true_eq]
  exact Compare.accepted _ _ _ _

def adapter := Device.key 4
def drive (q : Query) := q.program.seq adapter
def cost (q : Query) := Compare.turns q.b+2

theorem length (q : Query) : q.drive.cost=q.cost := by
  rw [drive,Device.cost_seq,program,Compare.length];rfl

theorem action (q : Query) : q.drive.action 4=encode (!q.accept) := by
  have e : q.program.action 4=0 ∨ q.program.action 4=4 := by
    rw [program,Compare.search,Compare.result]
    cases Compare.passed _ _ _ _ <;> decide
  rw [drive,Device.apply_seq,accept]
  rcases e with h|h <;> rw [h] <;> rfl

def initial (q : Query) (n k : Nat) (target : Row) : Row := fun i =>
  if i<0 then Dense.load q.drive.tape (Feedback.Five.OutPort.shield (tape n k target)) i
  else if i<8 then (packet 4).testBit i.toNat else false

def port (q : Query) (x : Row) := Ruler.frame (frame x q.cost) 2
def bankRow (q : Query) (x : Row) := main (q.port x)
def exit (q : Query) (x : Row) (k : Nat) := start (q.bankRow x) k
def elapsed (q : Query) (k : Nat) := 13*q.cost+10+26*k
def distance (q : Query) (k : Nat) : Int := 6*q.cost+6+18*k

theorem port_site (q : Query) (x : Row) (j : Int) :
    q.port x j=run x (13*q.cost+2) (j+2-6*q.cost) := by
  unfold port Ruler.frame frame
  rw [translate,←run_add];rfl

theorem bank_site (q : Query) (x : Row) (j : Int) :
    q.bankRow x j=run x (13*q.cost+10) (j-(6*q.cost+6)) := by
  have e : q.port x=fun i => run x (13*q.cost+2) (i-(6*q.cost-2)) := by
    funext i;rw [port_site];congr 1;omega
  rw [bankRow,main,e,translate,←run_add]
  congr 1;omega

theorem exit_site (q : Query) (x : Row) (k : Nat) (j : Int) :
    q.exit x k j=run x (q.elapsed k) (j-q.distance k) := by
  have e : q.bankRow x=fun j => run x (13*q.cost+10) (j-(6*q.cost+6)) := funext (q.bank_site x)
  rw [exit,raw,e,translate,←run_add,elapsed,distance]
  congr 1;omega

theorem issued (q : Query) (n k : Nat) (y : Row) :
    let x := q.initial n k y
    Ready (q.port x) n k y ∧ q.port x 0=(!q.accept) := by
  have e : q.drive.Live (q.initial n k y) (Feedback.Five.OutPort.shield (tape n k y)) 4 := by
    refine ⟨fun i h => if_pos h,?_⟩
    intro i l
    rw [initial,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]
  have z := q.drive.run e
  rw [q.action,show q.drive.tape.length=q.cost from q.length] at z
  obtain ⟨a,b,c⟩ := send z
  exact ⟨⟨a,c⟩,b⟩

def amount (q : Query) (n : Nat) := if q.accept then n+1 else n-1

theorem law (q : Query) (n k : Nat) (y : Row) (l : n/2<4^k) :
    let x := q.initial n k y
    let v := q.port x
    let u := q.exit x k
    rawInput v k=n ∧ value v k=q.amount n ∧ residual v k=q.amount n-1 ∧
      u 0=decide (q.amount n=0) ∧ u 1=true ∧ LeftEq u y := by
  obtain ⟨h,c⟩ := q.issued n k y
  obtain ⟨r,v,d,_⟩ := h.read l
  obtain ⟨e,b,g⟩ := h.release l
  have u : result n (!q.accept)=q.amount n := by unfold amount;cases q.accept <;> rfl
  rw [c,u] at v d b
  exact ⟨r,v,d,b,g,e⟩

theorem signed (q : Query) (n k : Nat) (y : Row) (l : n/2<4^k) :
    let r := value (q.port (q.initial n k y)) k
    (r=n+1 ↔ q.halts) ∧ (r=n-1 ↔ ¬q.halts) := by
  dsimp only
  rw [(q.law n k y l).2.1,←q.accepted,amount]
  cases q.accept <;> simp <;> omega

end Query
end Rule30.Two.Renewal.Sign
