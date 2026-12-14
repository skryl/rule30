import Rule30.CompassTurnLoop

/-!
One finite patch on blank exteriors. A crop of the current row
recovers both whole words and the unchanged arbitrary payload.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (Words state index)
open Ruler (frame)
open Pulse (Word)
open Tally (board)

def input (u : Words) (data : Word) := Gray.input (state (stretch u.rank)) data
def code := Gray.code

theorem prepare (u : Words) (data : Word) :
    code.row (input u data)=Panel.installed (board 0 data) u.rank := by
  rw [code,input,Gray.prepare,Gray.Panel.load,Gray.rankAt];rfl

def decode (k r : Nat) (x : Row) : Words × Word :=
  let y := Tally.decode 0 k r x
  (state (y.2.1/9),y.2.2)

def radius (n : Nat) (data : Word) :=
  Tally.radius 0 (board 0 data).cap (stretch n) data

theorem recovered (n : Nat) (data : Word) :
    decode data.length (radius n data) (Panel.installed (board 0 data) n)=(state n,data) := by
  rw [decode,radius,Panel.installed,
    Tally.exact_read 0 (stretch n) data (Nat.le_refl _) (Nat.le_refl _)]
  dsimp only
  rw [show stretch n/9=n by unfold stretch;omega]

theorem width (n m : Nat) (data : Word) :
    radius (iterateSource step n m) data=radius n data+2*Panel.elapsed (board 0 data) n m := by
  let q : Panel := board 0 data
  have e := (q.simulation n m).2.1
  have a (v : Nat) :
      radius v data=Tally.upper 0 data.length+2*(q.opening v+q.age q.cap) := rfl
  rw [a,a,←e]
  change _=_+2*q.elapsed n m
  omega

theorem loop (u : Words) (data : Word) (m : Nat) :
    let q : Panel := board 0 data
    let t := q.elapsed u.rank m
    let x := frame (code.row (input u data)) t
    let v := iterateSource next u m
    m≤t ∧ x=q.installed v.rank ∧
      decode data.length (radius u.rank data+2*t) x=(v,data) ∧
      q.reject x v.rank (index v.rank) 0=
        (!v.record (index v.rank) && !v.record (index v.rank+1)) ∧
      frame x (q.cost x v.rank)=q.installed (next v).rank := by
  let q : Panel := board 0 data
  obtain ⟨a,_,b⟩ := q.simulation u.rank m
  dsimp only
  rw [prepare,b,serial,Gray.rankAt,←width,advance,Gray.rankAt]
  exact ⟨a,rfl,recovered _ _,(q.observed rfl).1,(q.transition _).2⟩

end Rule30.Rotor.Front.Pair.Compass.Turn
