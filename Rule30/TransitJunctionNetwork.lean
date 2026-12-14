import Rule30.TransitJunctionTransfer

/-!
At every reached address, the very same scan is testing a fresh
answer from that address's own register. Each register captures the
result at its own next gate. The next upper probe agrees
up to polarity with the controller's E write. An additional physical
transfer law holds if the two addresses are adjacent.
-/
namespace Rule30.Transit.Junction
open Ruler Panel
open HeadContact (Train Reaches probe write)

variable {e : Train} {i l : Nat}

namespace Site
variable (s : Site e i) (n : Nat)

theorem higher (s : Site e i) (l : Nat) : Nonempty (Site e (i+l)) := by
  apply existsSite
  have u := s.far
  have v : e.ray (i+l)≤e.ray i := by
    cases l with
    | zero => exact Int.le_refl _
    | succ l =>
      have a := e.increasing (show i<i+(l+1) by omega)
      unfold Train.ray
      omega
  unfold Far at *
  omega

theorem joins (z : Site e (i+l)) (g : Test) (h : 2^l ∣ n+1) :
    let k := n/2^l
    let x := frame e.seed (launch e i n)
    let t := z.releaseAt g k
    let d := frame e.seed t (e.ray (i+l))
    t<launch e i n ∧ launch e i n=launch e (i+l) k ∧
      probe x e.site (e.distance (i+l))=d ∧ d= !HeadContact.digit n l ∧
      write x e.site (e.distance (i+l))= !d ∧
      frame e.seed (z.releaseAt g (k+1)) (e.ray (i+l))= !d := by
  have v := visit e i (n:=n) h
  have q := shared e i h
  have r := z.decision g (n/2^l)
  have eq := z.recaptured g (n/2^l)
  dsimp only at v r eq ⊢
  rw [q] at v ⊢
  have armed := Site.armed (e:=e) (i:=i+l) (n/2^l)
  refine ⟨(z.issued_before g _).2.2.1,rfl,r.2.1,r.1.symm.trans v.1,?_,
    eq.2.1.trans r.2.2.2.2⟩
  rw [← r.1]
  exact armed.cross

theorem every_gate (s : Site e i) (g : Nat → Test) (l : Nat)
    (a : Reaches (frame e.seed (launch e i n)) e.site (e.distance (i+l))) :
    ∃ z : Site e (i+l),
      let k := n/2^l
      let x := frame e.seed (launch e i n)
      let t := z.releaseAt (g l) k
      let d := frame e.seed t (e.ray (i+l))
      t<launch e i n ∧ probe x e.site (e.distance (i+l))=d ∧
        write x e.site (e.distance (i+l))= !d ∧
        frame e.seed (z.releaseAt (g l) (k+1)) (e.ray (i+l))= !d := by
  obtain ⟨z⟩ := s.higher l
  have q := joins n z (g l) ((reached e i n l).1 a)
  exact ⟨z,q.1,q.2.2.1,q.2.2.2.2⟩

theorem ahead (s : Site e i) :
    s.answerAt n<launch e (i+1) ((n+1)/2) ∧
    frame e.seed (launch e (i+1) ((n+1)/2)) (e.ray (i+1))=
      !frame e.seed (s.answerAt n) (e.ray i-1) := by
  have low := (s.read_window (lower s.v) n).2.2
  have le : e.spacing i*(n+2)≤e.spacing (i+1)*((n+1)/2+1) := by
    rw [Train.spacing,Train.spacing,Nat.pow_succ,← Nat.mul_assoc, Nat.mul_assoc (e.period*2^i)]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨Nat.lt_of_lt_of_le low le,?_⟩
  have a := congrArg Data.b (s.handlers n).2
  change frame e.seed (s.answerAt n) (e.ray i-1)=odd ((n+1)/2) at a
  obtain ⟨u⟩ := s.higher 1
  let g : Test := fun _ _ => false
  rw [(u.decision g _).1,u.issued,a]

theorem adjacent (s : Site e i) (eq : e.ray (i+1)=e.ray i-1) {y : Row}
    (m : Matches y (frame e.seed (s.answerAt n)) (e.ray i-1)) :
    let x := frame y (launch e (i+1) ((n+1)/2)-s.answerAt n)
    e.Armed (i+1) x ∧ probe x e.site (e.distance (i+1))= !y (e.ray i-1) ∧
      write x e.site (e.distance (i+1))=y (e.ray i-1) := by
  have u := ahead n s
  have le := Nat.le_of_lt u.1
  let dt := launch e (i+1) ((n+1)/2)-s.answerAt n
  have a := m.time dt
  have w := m.polar dt
  rw [eq] at u
  rw [← add,Nat.add_sub_of_le le] at a w
  rw [u.2] at w
  have b : e.Armed (i+1) (frame y dt) := by
    intro k h
    exact (a k (by omega)).trans (armed _ _ h)
  have c : frame y dt (e.ray (i+1))= !y (e.ray i-1) := by
    rw [eq]
    exact (show ∀ a b c : Bool, (a ^^ !c)=(b ^^ c) → a= !b by decide) _ _ _ w
  refine ⟨b,b.read.trans c,?_⟩
  change frame (frame y dt) (e.duration (i+1)) (e.ray (i+1))=_
  rw [b.cross,c,Bool.not_not]

end Site
end Rule30.Transit.Junction
