import Rule30.TransitRouterPhase
import Rule30.TransitPanelBridge

/-!
Choose one program bit b. At each return D alternates, the cell
above it is zero, and the cell immediately below it contains b.
The next tick writes b XOR D into that same program cell.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel
open Junction (odd)

variable (s : Base) (b : Bool)

def pre : Row := fun k =>
  if k=s.q then b else frame s.e.seed (s.stage b) k

theorem stage_shift (n : Nat) :
    s.Slot (s.stage b+s.p*n) ∧ s.d (s.stage b+s.p*n)=(!b ^^ odd n) ∧
      s.bit (s.stage b+s.p*n)=s.bit (s.stage b) := by
  induction n with
  | zero => simp [odd,(s.aligned b).2.1,(s.aligned b).2.2]
  | succ n ih =>
    obtain ⟨⟨v,u⟩,d,k⟩ := ih
    rw [Nat.mul_succ,← Nat.add_assoc,Slot,s.delta_same,s.u_same,s.d_flip,d,Junction.next]
    unfold delta at v
    exact ⟨⟨v,u⟩,by cases b <;> simp,(show ∀ a b c : Bool,
      (a ^^ b)=false → a=c → b=c by decide) _ _ _ v k⟩

theorem prepared : Matches (s.pre b) (frame s.e.seed (s.stage b)) s.q :=
  fun _ h => if_neg (by omega)

theorem control (t : Nat) :
    Matches (frame (s.pre b) t) (frame s.e.seed (s.stage b+t)) s.q := by
  rw [add]
  exact (s.prepared b).time t

theorem inputs (n : Nat) :
    let x := frame (s.pre b) (s.p*n)
    x (s.j+1)=false ∧ x s.j=(!b ^^ odd n) ∧ x s.q=b := by
  obtain ⟨a,v,c⟩ := s.stage_shift b n
  have h := s.control b (s.p*n)
  have z := (s.prepared b).polar (s.p*n)
  rw [← add,show frame s.e.seed (s.stage b+s.p*n) s.q=_ from c,
    show s.pre b s.q=b by simp [pre]] at z
  exact ⟨(h _ (by unfold q;omega)).trans a.2,(h _ (by unfold q;omega)).trans v,
    (show ∀ a b c : Bool, (a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ z⟩

theorem gate (x : Row) (h : x (s.j+1)=false) :
    frame x 1 s.q=(x s.q ^^ x s.j) := by
  have z := update x 0 s.q
  rw [origin,show s.q+1=s.j by unfold q;omega,show s.q+2=s.j+1 by unfold q;omega,
    h,Bool.or_false] at z
  exact z

theorem output (n : Nat) :
    frame (s.pre b) (s.p*n+1) s.q= !odd n := by
  obtain ⟨u,d,k⟩ := s.inputs b n
  rw [add,s.gate _ u,k,d]
  exact (show ∀ a c : Bool, (a ^^ (!a ^^ c))= !c by decide) _ _

theorem template (n : Nat) :
    Matches (frame (s.pre b) (s.p*n)) (frame s.e.seed s.r) s.j := by
  have a : Matches (frame s.e.seed s.p) s.e.seed s.j := (Junction.rays s.e s.i).2
  have c (m : Nat) : Matches (frame s.e.seed (s.r+s.p*m)) (frame s.e.seed s.r) s.j := by
    rw [Nat.add_comm,add]
    exact (a.times m).time s.r
  intro k h
  rw [s.control b _ k (by unfold q;omega),stage]
  split
  · rw [Nat.add_assoc,Nat.add_comm s.p,← Nat.mul_succ]
    exact c _ _ h
  exact c _ _ h

theorem restored : Matches (frame (s.pre b) (2*s.p)) (s.pre b) (s.q-1) := by
  have z := s.inputs b 2
  have a := s.inputs b 0
  have v := s.template b 0
  rw [Nat.mul_zero,origin] at a v
  rw [Nat.mul_comm]
  intro k l
  rcases show k=s.q ∨ k=s.j ∨ s.j<k by unfold q at *;omega with u|u|u
  · rw [u,z.2.2,a.2.2]
  · rw [u,z.2.1,a.2.1];rfl
  exact ((s.template b 2) k u).trans (v k u).symm

end Rule30.Transit.Router.Base
