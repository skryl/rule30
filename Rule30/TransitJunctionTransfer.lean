import Rule30.TransitJunctionDates

/-!
Causal tests on separately initialized rows. Any replacement of D
and all lower cells at the release changes the next scan's stop
decision according to the new D. The same D controls the two lower
writes, and the complement produced by the scanner is preserved
as the next gate result.
-/
namespace Rule30.Transit.Junction.Site
open Ruler Panel
open HeadContact (Train Stops Reaches probe write)

variable {e : Train} {i : Nat} {y : Row} (s : Site e i) (f : Test) (n : Nat)

private theorem transfer_bit {x : Row} {j : Int} {t u : Nat}
    (m : Matches y (frame x t) j) (le : t≤u) :
    (frame y (u-t) j ^^ y j)=(frame x u j ^^ frame x t j) := by
  have q := m.polar (u-t)
  rw [← add,Nat.add_sub_of_le le] at q
  exact (show ∀ a b c d : Bool, (a ^^ c)=(b ^^ d) → (a ^^ b)=(c ^^ d) by decide) _ _ _ _ q

theorem transfer (m : Matches y (frame e.seed (s.releaseAt f n)) (e.ray i)) :
    let x := frame y (launch e i n-s.releaseAt f n)
    e.Armed i x ∧
      probe x e.site (e.distance i)=y (e.ray i) ∧
      (Stops x e.site (e.distance i) ↔ y (e.ray i)=true) ∧
      frame y (contact e i n-s.releaseAt f n) (e.ray i)= !y (e.ray i) ∧
      frame y (s.answerAt n-s.releaseAt f n) (e.ray i)= !y (e.ray i) := by
  have b := s.issued_before f n
  have z := s.interval f n
  have h := m.time (launch e i n-s.releaseAt f n)
  rw [← add,Nat.add_sub_of_le (show s.releaseAt f n≤launch e i n by omega)] at h
  have a : e.Armed i (frame y (launch e i n-s.releaseAt f n)) :=
    fun k u => (h k u).trans (armed n _ u)
  have r := transfer_bit m (show s.releaseAt f n≤launch e i n by omega)
  rw [(s.decision f n).1,Bool.xor_self] at r
  have eq := (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ r
  have c := transfer_bit m (show s.releaseAt f n≤contact e i n by omega)
  have d := transfer_bit m (show s.releaseAt f n≤s.answerAt n by omega)
  rw [(s.recaptured f n).1] at d
  rw [(s.decision f n).2.2.2.2] at c d
  have flip : ∀ a b c : Bool, (a ^^ b)=(!c ^^ c) → a= !b := by decide
  exact ⟨a,a.read.trans eq,a.stops.trans (by rw [eq]),flip _ _ _ c,flip _ _ _ d⟩

/-- Initialize an arbitrary four-site lower register at the physical
load. The raw instruction and the full reload are independent of the
tape below it and of the spacer. -/
theorem handler (m : Matches y (frame e.seed (s.handleAt n)) (e.ray i)) :
    let u := read y (e.ray i)
    let w := read (frame y (s.answerAt n-s.handleAt n)) (e.ray i)
    let r := read (frame y (s.handleAt (n+1)-s.handleAt n)) (e.ray i)
    w=change u ∧ r=w := by
  have h : Matches y (frame s.v.down.x (s.v.down.load (lower s.v) (n+1))) s.v.down.j := by
    rw [s.v.low.1,s.v.low.2.1,s.address,s.origin,← add]
    exact m
  have a := (s.v.down.instruction (lower s.v) (n+1) h).1
  have b := s.v.down.order (lower s.v) (n+1)
  let t := s.v.down.load (lower s.v) (n+1)
  let u := s.v.down.write (lower s.v) (n+1)
  let v := s.v.down.load (lower s.v) (n+1+1)
  have c := h.time (u-t)
  rw [← add,Nat.add_sub_of_le (show t≤u from Nat.le_of_lt b.2.1)] at c
  have d := s.v.down.keep (lower s.v) (n+1) c
  rw [← add,show u-t+(v-u)=v-t by unfold u t v;omega] at d
  rw [s.v.low.2.1,s.address] at a d
  simp only [answerAt,reply,handleAt,useAt,Nat.add_sub_add_left]
  exact ⟨a.trans (changed _),d⟩

theorem branch (m : Matches y (frame e.seed (s.releaseAt f n)) (e.ray i)) :
    let a := s.releaseAt f n
    let d := y (e.ray i)
    let u := read (frame y (s.handleAt n-a)) (e.ray i)
    let w := read (frame y (s.answerAt n-a)) (e.ray i)
    let r := read (frame y (s.handleAt (n+1)-a)) (e.ray i)
    u.a=d ∧ w.b=(u.b ^^ !d) ∧ w.d=(u.d ^^ (!d && u.b)) ∧ r=w := by
  have a := s.issued_before f n
  have b := s.interval f n
  have l := s.issued_before f (n+1)
  have t := s.interval f (n+1)
  have le : s.releaseAt f n≤s.handleAt n := by omega
  have d := transfer_bit m le
  have eq : frame e.seed (s.handleAt n) (e.ray i)=
      frame e.seed (s.releaseAt f n) (e.ray i) := (s.receives f n).1
  rw [eq,Bool.xor_self] at d
  have z : (read (frame y (s.handleAt n-s.releaseAt f n)) (e.ray i)).a=y (e.ray i) :=
    (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ d
  have p := m.time (s.handleAt n-s.releaseAt f n)
  rw [← add,Nat.add_sub_of_le le] at p
  have k := s.handler n p
  dsimp only at k ⊢
  rw [← add,← add,show s.handleAt n-s.releaseAt f n+(s.answerAt n-s.handleAt n)=
      s.answerAt n-s.releaseAt f n by omega,
    show s.handleAt n-s.releaseAt f n+(s.handleAt (n+1)-s.handleAt n)=
      s.handleAt (n+1)-s.releaseAt f n by omega] at k
  refine ⟨z,?_,?_,k.2⟩ <;> rw [k.1,change,z]

theorem feedback (m : Matches y (frame e.seed (contact e i n)) (e.ray i)) :
    frame y (s.answerAt n-contact e i n) (e.ray i)=y (e.ray i) ∧
      frame y (s.loadAt f (n+1)-contact e i n) (e.ray i)=
        (y (e.ray i) ^^ f (mid (n+1)) (high (n+1))) ∧
      frame y (s.releaseAt f (n+1)-contact e i n) (e.ray i)=y (e.ray i) := by
  have a := s.interval f n
  have b := s.issued_before f (n+1)
  have u := transfer_bit m (show contact e i n≤s.answerAt n by omega)
  have v := transfer_bit m (show contact e i n≤s.loadAt f (n+1) by omega)
  have w := transfer_bit m (show contact e i n≤s.releaseAt f (n+1) by omega)
  rw [(s.recaptured f n).1,Bool.xor_self] at u
  rw [(s.recaptured f n).2.2] at v
  rw [(s.recaptured f n).2.1,Bool.xor_self] at w
  have c : ∀ a b : Bool, (a ^^ b)=false → a=b := by decide
  exact ⟨c _ _ u,
    (show ∀ a b c d : Bool, (a ^^ b)=(c ^^ d ^^ c) → a=(b ^^ d) by decide) _ _ _ _ v,c _ _ w⟩

end Rule30.Transit.Junction.Site
