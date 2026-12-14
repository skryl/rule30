import Rule30.CompassBorrowCounter

/-!
Literal readings and handoffs. At the decision, both bits of the
source have already been used and the old parity of B is intact.
The next conditional write consumes that updated parity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Ruler

def observedA (x : Row) := (x 26).toNat+2*(x 25).toNat
def observedB (x : Row) : Int := (x 22).toNat+2*(second x).toNat

theorem Good.read {x : Row} {s : State} (h : Good x s) :
    observedA x=s.a.val ∧ observedB x=s.b%4 := by
  obtain ⟨c,d,_,_,p⟩ := h.1.initial
  rw [observedA,observedB,c,d,p,h.2]
  exact ⟨s.low,s.raw⟩

theorem read (s : State) (n : Nat) :
    let x := visit s n
    let u := iterateSource next s n
    observedA x=u.a.val ∧ observedB x=u.b%4 ∧
    observedA (frame x 64)=(next u).a.val ∧ observedB (frame x 64)=(next u).b%4 := by
  have h := active s n
  have e : Four.Signed.East (visit s n) := by rw [visit.page];exact page.east _
  exact ⟨h.read.1,h.read.2,((Good.step e).mpr h).read⟩

theorem operation (s : State) (n : Nat) :
    let x := visit s n
    let u := iterateSource next s n
    x 24=false ∧ x 23=false ∧ x 22=u.p ∧
    frame x 47 24=decide (u.a=0) ∧ frame x 47 23=false ∧ frame x 47 22=u.p ∧
    frame x 48 22=(u.p ^^ frame x 47 24) ∧
    frame x 64 22=frame x 48 22 ∧ frame x 64 22=(next u).p ∧
    frame x 64 23=false ∧ frame x 64 24=false ∧
    frame x 111 22=frame x 48 22 ∧ frame x 111 24=decide ((next u).a=0) := by
  let u := iterateSource next s n
  have h := (active s n).1
  obtain ⟨_,_,q,r,a⟩ := h.initial
  obtain ⟨b,c,d⟩ := h.flag
  obtain ⟨g,i,j,k,l⟩ := h.consume
  have z : u.port.next.a=(next u).a.val := by rw [← u.advance,State.low]
  have higher : decide ((next u).a.val=0)=decide ((next u).a=0) := by simp;omega
  change _=decide (u.port.next.a=0) at l
  rw [z,higher] at l
  refine ⟨q,r,a,b.trans u.zero,c,d,?_,g,?_,i,j,k,l⟩
  · rw [b,h.write]
    rfl
  rw [g,h.write,State.parity]
  rfl

theorem command (s : State) (n : Nat) :
    let x := visit s n
    let u := iterateSource next s n
    let w := frame x 47 24
    (w=true ↔ n%4=s.a.val) ∧ (next u).b=u.b-w.toNat ∧
      second (frame x 64)=(second x ^^ (w && !x 22)) := by
  have h := (active s n).1
  dsimp only
  rw [h.flag.1,h.initial.2.2.2.2,h.second,State.zero]
  refine ⟨?_,?_,rfl⟩
  · rw [decide_eq_true_eq]
    exact when s n
  unfold next
  split <;> simp_all

theorem tests (s : State) (n : Nat) :
    let x := visit s n
    let y := Switch.flip (frame x 47) 24
    let z := Switch.flip (frame x 48) 22
    frame y 1 22=(!frame x 48 22) ∧ frame y 17 22=(!frame x 64 22) ∧
      frame y 17 25=frame x 64 25 ∧ frame y 17 26=frame x 64 26 ∧
      frame z 39 21=(!frame x 87 21) := by
  obtain ⟨a,b,c,d⟩ := (active s n).1.test
  exact ⟨a,b,c,d,(active s n).1.transmit⟩

end Rule30.Rotor.Front.Pair.Compass.Borrow
