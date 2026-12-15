import Rule30.CompassBellCrestTempoFieldCarryHeadsCoverage

/-! One local change puts the complete western half-line in the
state an independent installation of the altered input uses for the
next job. This agreement holds again at each later job boundary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity Touch job remaining)

inductive Edit where
  | first (useClass : Bool)
  | phase
  | second

def resume (x : Row) (t : Nat) (j : Int) (a : Bool) : Edit → Row
  | .first g => run (rewrite x t j g true) 568
  | .phase => Phase.follow x (t+delay a) j a true
  | .second => run (Duo.mark (run x (t+delay a)) (j-1067+↑(delay a)) true) (568-delay a)

def post (u v : Word) (b : Bool) :=
  let w := u++b::v
  run (seed w) (time (feed w u)+1668)

def variant (u v : Word) (b : Bool) (k : Edit) :=
  let w := u++b::v
  resume (seed w) (time (feed w u)+1100) (spot w u) (parity u) k

theorem readyPost (u v : Word) (b : Bool) :
    Ready (post u v b) (count (u++b::v)) (remaining v) (parity u^^b) := by
  obtain ⟨_,p,e,_,h⟩ := dataTouch u v b
  have g := h.next
  change Ready _ _ _ ((Phase.toggle b).output _) at g
  rw [Phase.xor,←run_add] at g
  rw [post,show time (feed (u++b::v) u)=p by omega]
  exact g

theorem secondChanged (u v : Word) (b : Bool) :
    Ready (variant u v b .second) (count (u++b::v)) (remaining v) (parity u^^(!b)) := by
  obtain ⟨l,p,e,_,h⟩ := dataTouch u v b
  have g := h.changed false true
  change Ready _ _ _ ((Phase.toggle b).changed _ _ _) at g
  rw [←l,Phase.changedData,Bool.xor_false,Bool.xor_true,trial,Carry.next,Carry.first,
    show ∀x j,Duo.mark x j false=x from fun _ _ => rfl,←run_add,←run_add,←Nat.add_assoc p,
    show spot (u++b::v) u-1182+115=spot (u++b::v) u-1067 by omega] at g
  rw [variant,resume,show time (feed (u++b::v) u)=p by omega]
  exact g

theorem changed (u v : Word) (b : Bool) (k : Edit) :
    Ready (variant u v b k) (count (u++b::v)) (remaining v) (parity u^^(!b)) := by
  have f (a : Bool) : ((a^^true)^^b)=(a^^(!b)) := by cases a <;> cases b <;> decide
  cases k with
  | first g =>
    have r := advance (dataTouch u v b) g true
    change Ready _ _ _ ((Phase.toggle b).output _) at r
    rw [Phase.xor,f,Nat.add_sub_cancel] at r
    exact r
  | phase =>
    have r := ((dataTouch u v b).response true).2
    change Ready _ _ _ ((Phase.toggle b).output _) at r
    rw [Phase.xor,f] at r
    exact r
  | second => exact secondChanged u v b

theorem alternate (u p r : Word) (b : Bool) (k : Edit) :
    let v := p++r
    let n := count (u++b::v)
    let x := run (variant u v b k) (1668*p.length)
    let y := run (post u v (!b)) (1668*p.length)
    (∀i≤slot n (remaining r),x i=y i) ∧
    Phase.contact x (slot n (remaining r)) r.isEmpty
      (parity (u++(!b)::p)) (Phase.operand r) := by
  have c := changed u (p++r) b k
  have a := readyPost u (p++r) (!b)
  have d : count (u++(!b)::(p++r))=count (u++b::(p++r)) := by
    simp [overall]
  have z : remaining (p++r)=Phase.cards p++remaining r := by
    simp [remaining,Phase.cards]
  rw [d,z] at a
  rw [z] at c
  have g := a.prefix (Phase.cards p)
  have h := c.prefix (Phase.cards p)
  have l : time (Phase.cards p)=1668*p.length := by simp [time,Phase.cards]
  rw [l,Phase.fold] at g h
  refine ⟨?_,?_⟩
  · intro i hi
    rcases (show i=slot (count (u++b::(p++r))) (remaining r) ∨ i<slot (count (u++b::(p++r))) (remaining r) by omega) with rfl | f
    · exact h.1.trans g.1.symm
    exact (h.2 i f).trans (g.2 i f).symm
  rw [Phase.parityAppend,Phase.parity,←Bool.xor_assoc]
  exact Phase.seenLater h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
