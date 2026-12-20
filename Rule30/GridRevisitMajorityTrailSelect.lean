import Rule30.BobbinLogicTailBoundaryPulseRaw

/-!
A common suffix converts two distinguishable boundary histories into opposite register states. The counter pulses already spent are included in their common prefix.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

def pay (near : Bool) (s : Tape) := if near then drop (Raw.load s) 1 else Raw.load s
def port (n : Nat) (near : Bool) := if near then n-1 else n
def digit (near : Bool) (c : Carry) := if near then decide (c=warm) else c.bit
def served (x : Tape) (s : Tape) (n d : Nat) (b : Bool) :=
  Mark (steps x d) n (register b) ∧ drop (steps x d) n=s

theorem hand (hn : 3≤n) (q : state (push x) n=c) (r : Bool)
    (h : r=true → c≠hot) (z : drop x n=pay r s) :
    served x s (port n r+138) 85 (!(digit r c)) := by
  have e : triple (x (n-2)) (x (n-1))=c := by
    have g := Growth.decode x (n-2)
    rw [show n-2+2=n by omega,show n-2+1=n-1 by omega,q] at g
    exact g.symm
  cases r
  · have r : x (n-1)=digit false c := by rw [←e];cases x (n-2) <;> cases x (n-1) <;> rfl
    rw [←r]
    exact Raw.run (n:=n) (by omega) z
  · have r : x (n-1)=false ∧ x (n-2)=digit true c := by
      have g := h rfl
      rw [←e] at g ⊢
      revert g; cases x (n-2) <;> cases x (n-1) <;> decide
    have p : drop x (n-1)=Raw.load s := by
      funext i
      cases i with
      | zero => exact r.1
      | succ i =>
        rw [drop,show n-1+i.succ=n+i by omega]
        rw [Nat.add_comm i 1]
        exact congrFun z i
    have a := Raw.run (by omega) p
    rw [show n-1-1=n-2 by omega,r.2] at a
    exact a

def install (p : Trace) (r : Bool) (s : Tape) :=
  Repeat.unscan p.reverse (pay r s)

theorem launch (hn : 3≤n) (h : Future x n (u++c::v)) (r : Bool)
    (g : r=true → c≠hot) (d : drop x n=install u r s) :
    served x s (port n r+138) (u.length+85) (!(digit r c)) := by
  have y : Future x n (u.reverse.reverse++c::v) := by simpa using h
  obtain ⟨l,m⟩ := Live.split y
  rw [At,List.length_reverse] at l
  rw [List.length_reverse] at m
  have p : drop (steps x u.length) n=pay r s := by
    rw [Repeat.before,l,d,install,Repeat.packed]
  rw [served,steps_add]
  exact hand hn (future_cons.mp m).1 r g p

theorem diverge (h : a≠b) :
    ∃r : Bool, (r=true → a≠hot) ∧ (r=true → b≠hot) ∧ digit r a=(!digit r b) := by
  cases a <;> cases b <;> revert h <;> decide

theorem distinguish (hn : 3≤n) (h : a≠b) (u : Trace) (s : Tape) :
    ∃t : Tape, ∃m, ∃z : Bool,
      (∀x v, Future x n (u++a::v) → drop x n=t → served x s m (u.length+85) z) ∧
      (∀y w, Future y n (u++b::w) → drop y n=t → served y s m (u.length+85) (!z)) := by
  obtain ⟨r,l,k,e⟩ := diverge h
  refine ⟨install u r s,port n r+138,!(digit r a),fun _ _ p q=>launch hn p r l q,?_⟩
  intro y w p q
  rw [Bool.not_not,e]
  exact launch hn p r k q

end Trail

end Rule30.Grid.Revisit.Majority
