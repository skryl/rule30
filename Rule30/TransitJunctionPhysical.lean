import Rule30.TransitJunctionCompiler
import Rule30.TransitJunctionRegister

/-!
The interval implementing f works on every A,B,T assignment. In a
separate test preserving the suffix above T, both choices of T and
any lower tape give the corresponding physical scan decision.
-/
namespace Rule30.Transit.Junction.Site
open Ruler Panel
open HeadContact (Train Stops probe)

variable {e : Train} {i : Nat} {y : Row} (s : Site e i) (f : Test) (n : Nat)

theorem arbitrary (m : Matches y (frame e.seed (s.loadAt f n)) (e.ray i+3)) :
    let u := Panel.read y (e.ray i+3)
    Panel.read (frame y (s.releaseAt f n-s.loadAt f n)) (e.ray i+3)=
      ⟨u.a,u.b,u.d ^^ f u.a u.b⟩ := by
  let k := n
  let g := upper s.v f n
  have u : Matches y (frame s.v.up.x (s.v.up.load g k)) s.v.up.j := by
    rw [s.v.high.1,s.v.high.2.1,s.address,s.origin,← add]
    exact m
  have q := (s.v.up.instruction g k u).1
  rw [s.v.high.2.1,s.address] at q
  have eq : s.releaseAt f n-s.loadAt f n=s.v.up.write g k-s.v.up.load g k :=
    Nat.add_sub_add_left _ _ _
  dsimp only
  rw [eq,q]
  simp only [g,k,high_op,Junction.logic,Gate.act,Bool.xor_false]

theorem tested (m : Matches y (frame e.seed (s.loadAt f n)) (e.ray i)) :
    let u := Panel.read y (e.ray i+3)
    let d := u.d ^^ f u.a u.b
    let z := frame y (launch e i n-s.loadAt f n)
    e.Armed i z ∧ probe z e.site (e.distance i)=d ∧
      (Stops z e.site (e.distance i) ↔ d=true) ∧
      frame y (s.answerAt n-s.loadAt f n) (e.ray i)= !d := by
  have a := s.issued_before f n
  have b := s.interval f n
  have eval := congrArg Data.d (s.arbitrary f n (fun k v => m k (by omega)))
  dsimp only [Panel.read,Cells.read,Panel.cells] at eval
  rw [show e.ray i+3-3=e.ray i by omega] at eval
  have h := m.time (s.releaseAt f n-s.loadAt f n)
  rw [← add,Nat.add_sub_of_le (Nat.le_of_lt a.2.1)] at h
  have z := s.transfer f n h
  dsimp only at z
  rw [← add,← add,← add,eval,
    show s.releaseAt f n-s.loadAt f n+(launch e i n-s.releaseAt f n)=
      launch e i n-s.loadAt f n by omega,
    show s.releaseAt f n-s.loadAt f n+(s.answerAt n-s.releaseAt f n)=
      s.answerAt n-s.loadAt f n by omega] at z
  dsimp only [Panel.read,Cells.read,Panel.cells]
  rw [show e.ray i+3-3=e.ray i by omega]
  exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.2⟩

end Rule30.Transit.Junction.Site
