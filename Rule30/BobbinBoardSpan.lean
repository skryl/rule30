import Rule30.BobbinBoardBudget
import Rule30.QueueVetoCompareSimulation

/-! An obstruction visible in the finite Rule 30 input. No Board
parameters or source witness need to be supplied to the decision
procedure. It also covers receivers with no matched source tape. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound
open QueueVeto.Compare (Board)
open QueueVeto.Bobbin (socket)
open Watched (alarm)
set_option maxRecDepth 12000
set_option Elab.async false

def Installed (x : Row) := ∃ b : Board,x=b.row

def span (b : Board) := 40*b.trigger+2*b.flight+62*b.n+111
def slack (b : Board) := 26*b.flight+806*b.n+639
def delay (b : Board) (k : Nat) := { b with k := k }

variable (b : Board)

theorem location : b.shift+↑(span b)=b.crown+19 := by
  unfold span Board.shift Board.links Board.station Board.cut Board.crown QueueVeto.Compare.edge
  omega

theorem last : Last b.row (span b) := by
  have e := location b
  constructor
  · rw [Board.row,Copper.place,e,b.header _ (by omega),Board.top,
      show b.crown+19-b.crown=19 by omega]
    rfl
  intro i l
  rw [Board.row,Copper.place,b.header _ (by omega),Board.top]
  by_cases f : b.shift+i-b.crown=20
  · rw [f]
    rfl
  exact socket.north _ (by change (21:Int)≤_;omega)

theorem gap : 13*span b=4*b.due+slack b := by
  unfold span slack Board.due Board.links
  omega

theorem visible : 4*b.due<13*span b := by
  rw [gap]
  unfold slack
  omega

theorem prompt {x : Row} (h : Installed x) : Prompt x := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨span c,last c,fun f => ⟨c.due,visible c,(c.report (c.decision.mp f)).1⟩⟩

theorem physical {e : Encoding} {w : List Bool} (h : Installed (e.row w)) :
    answer e w=true ↔ alarm.eventually (e.row w) := exactAnswer (prompt h)

abbrev Compiler := Two.CM.Table → Two.CM.State → List Bool

def via (e : Encoding) (c : Compiler) (p : Two.CM.Table) (s : Two.CM.State) :=
  answer e (c p s)

theorem decides (e : Encoding) (c : Compiler)
    (range : ∀ p s,Installed (e.row (c p s)))
    (faithful : ∀ p s,alarm.eventually (e.row (c p s)) ↔ Two.CM.Terminates p s) (p s) :
    via e c p s=true ↔ Two.CM.Terminates p s :=
  (physical (range p s)).trans (faithful p s)

theorem unbounded (k : Nat) : k<span (delay b k) := by
  let c := delay b k
  have a : 0<c.unit := by have := c.enough;omega
  have l := Nat.le_mul_of_pos_left (1+4*(c.size+1+c.k)) a
  change 1+4*(c.size+1+k)≤c.release at l
  change k<span c
  unfold span Board.trigger Board.land
  omega

/-- No smaller rational slope works uniformly, even with additive
slack and all fields fixed except the independent offset. -/
theorem sharp (p q c : Nat) (h : 4*p<13*q) :
    ∃ k,p*span (delay b k)+c<q*(delay b k).due := by
  let k := q*slack b+4*c
  refine ⟨k,?_⟩
  have g := unbounded b k
  change q*slack b+4*c<span (delay b k) at g
  have a := Nat.mul_le_mul_right (span (delay b k)) (show 4*p+1≤13*q by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm 13 q,Nat.mul_assoc q 13,
    gap,Nat.mul_add,Nat.mul_left_comm q 4,show slack (delay b k)=slack b from rfl] at a
  omega

end Rule30.ForwardLoom.Bobbin.BoardBound
