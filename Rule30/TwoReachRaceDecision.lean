import Rule30.TwoReachRaceRouter

/-!
The incoming borrow and exact first-halt coincidence share a packet.
An arbitrary Boolean function of the two controls subtraction. The
incoming bit and the event can both be read before the selection.
-/
namespace Rule30.Two.Reach.Race.Decision
open Feedback.Five (State packet)
open Recurrent (frame)

abbrev Table := Bool → Bool → Bool

def pair (q t : Bool) : State := ⟨2*q.toNat+t.toNat,by cases q <;> cases t <;> decide⟩
def select (f : Table) (s : State) := f (decide (2≤s.val)) (decide (s.val%2=1))

theorem decoder (f : Table) (q t : Bool) : select f (pair q t)=f q t := by
  cases q <;> cases t <;> rfl

theorem flags (q t : Bool) :
    (packet (pair q t)).testBit 2=(!q) ∧ (packet (pair q t)).testBit 5=t := by
  decide +revert +kernel

def slots (d e : Shape) (h : Nat) := 3*count d e equality h
def rounds (d e : Shape) (h : Nat) := 8+slots d e h+10

variable {d e : Shape} (x : Job d) (y : Job e) (h : Nat) (f : Table)

def compile : Router := ⟨Station.source x y equality h,select f⟩

theorem turns : (compile x y h f).turns=rounds d e h := by
  rw [Router.turns,compile,Station.cost];rfl

theorem result (q : Bool) :
    (compile x y h f).result q=pair q (tied x y h) := by
  rw [Router.result,compile,Station.action,same_time]
  cases q <;> cases tied x y h <;> rfl

theorem issue (q : Bool) :
    (compile x y h f).issue q=f q (tied x y h) := by
  rw [Router.issue,result]
  exact decoder _ _ _

theorem raw {w : Row} (a : (compile x y h f).Seen w) :
    frame w (8+slots d e h) 2=(!w 0) ∧ frame w (8+slots d e h) 5=tied x y h ∧
      run w (13*rounds d e h) (2-6*(rounds d e h:Int))=f (w 0) (tied x y h) := by
  have p := a.output
  rw [result,show (compile x y h f).device.cost=slots d e h from Station.cost x y equality h] at p
  have u := a.wire
  rw [Router.at_site,turns,issue] at u
  have b := flags (w 0) (tied x y h)
  exact ⟨(p 2 (by decide)).symm.trans b.1,(p 5 (by decide)).symm.trans b.2,u⟩

theorem full {w : Row} (a : (compile x y h f).Seen w) (k : d.Total h) :
    (frame w (8+slots d e h) 5=true ↔ EqualTime x y) ∧
    run w (13*rounds d e h) (2-6*(rounds d e h:Int))=
      f (w 0) (frame w (8+slots d e h) 5) := by
  have g := raw x y h f a
  rw [g.2.1,g.2.2,end_tie x y k]
  exact ⟨.rfl,rfl⟩

end Rule30.Two.Reach.Race.Decision
