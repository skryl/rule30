import Rule30.TransitRouterProgram

/-!
Whole-row execution and two exact signals. The instruction marker
detects every terminal gate. The launch marker singles out the
subset which physically activate the final scanner.
-/
namespace Rule30.Transit.Router
open Ruler Panel
open Junction (odd)

def Turn (x : Row) := ∃ bs, Reads x bs ∧ (core bs).turn x

def Fire (x : Row) := ∃ bs, Reads x bs ∧ (core bs).emit x

variable (bs : List Bool) (b d : Bool) (h : Nat)

theorem step :
    frame (seed bs b d h) (core bs).p=seed bs b (!d) (h+(d ^^ b).toNat) :=
  (core bs).step b d h

theorem progress (n : Nat) :
    rank b (d ^^ odd n) (h+(n+(d ^^ b).toNat)/2)=rank b d h+n := by
  unfold rank
  by_cases l : n%2=1
  · rw [odd,decide_eq_true l]
    cases b <;> cases d <;> simp <;> omega
  rw [odd,decide_eq_false l]
  cases b <;> cases d <;> simp <;> omega

theorem trajectory (n : Nat) :
    frame (seed bs b d h) ((core bs).p*n)=
      seed bs b (d ^^ odd n) (h+(n+(d ^^ b).toNat)/2) := by
  let s := core bs
  have u := s.next (rank b d h)
  have t := s.next (rank b d h+n)
  rw [show rank b d h+n+1=rank b d h+1+n by omega,Nat.mul_add] at t
  rw [seed,Base.encode,← add,seed,Base.encode,progress,
    show s.tick (rank b d h)+s.p*n=s.tick (rank b d h+n) by omega]

theorem ongoing (t : Nat) :
    (core bs).Live b (frame (seed bs b d h) t)
      ((core bs).tick (rank b d h)+t) :=
  ((core bs).live b _).time t

theorem exact_turn (t : Nat) :
    Turn (frame (seed bs b d h) t) ↔ (core bs).p ∣ t := by
  let s := core bs
  have a := (ongoing bs b d h t).step (Base.clear root_blank (records bs))
  rw [show s.tick (rank b d h)+t+1=s.tick (rank b d h)+1+t by omega,
    Base.next,← Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)] at a
  constructor
  · rintro ⟨cs,q,v⟩
    rw [← (reads bs b d h t cs).mp q] at v
    exact a.mp v
  intro v
  exact ⟨bs,(reads bs b d h t bs).mpr rfl,a.mpr v⟩

theorem exact_fire (t : Nat) :
    Fire (frame (seed bs b d h) t) ↔
      2*(core bs).p ∣ (core bs).p*(rank b d h+1)+t := by
  let s := core bs
  have a := (ongoing bs b d h t).enabled (Base.clear root_blank (records bs))
  rw [show s.tick (rank b d h)+t+1=s.tick (rank b d h)+1+t by omega,Base.next] at a
  constructor
  · rintro ⟨cs,q,v⟩
    rw [← (reads bs b d h t cs).mp q] at v
    exact a.mp v
  intro v
  exact ⟨bs,(reads bs b d h t bs).mpr rfl,a.mpr v⟩

theorem operation :
    let s := core bs
    let x := seed bs b d h
    s.Cell b x ∧ x s.j=d ∧ x s.q=b ∧
      (Fire x ↔ (d ^^ b)=true) ∧
      ((d ^^ b)=true → frame x 1=(s.child b).e.install h) ∧
      ((d ^^ b)=false → frame x 1 s.q=false ∧ frame x (s.p+1)=(s.child b).e.install h) := by
  let s := core bs
  have v := s.prepared_row b d h
  have g := ((s.live b _).visible (Base.clear root_blank (records bs))
    (t:=s.tick (rank b d h)) ((s.live b _).step (Base.clear root_blank (records bs)) |>.mpr
      (by rw [s.next];exact Nat.dvd_mul_right _ _)))
  refine ⟨g.1,v.2.2.1,v.2.2.2.1,?_,s.enabled b d h,s.quiet b d h⟩
  have z : Reads (seed bs b d h) bs := by
    simpa only [origin] using (reads bs b d h 0 bs).mpr rfl
  have j : s.emit (seed bs b d h) ↔ (seed bs b d h s.j ^^ b)=true := g.2
  rw [show seed bs b d h s.j=d from v.2.2.1] at j
  constructor
  · rintro ⟨cs,c,w⟩
    have eq : bs=cs := (reads bs b d h 0 cs).mp (by rwa [origin])
    rw [← eq] at w
    exact j.mp w
  intro w
  exact ⟨bs,z,j.mpr w⟩

end Rule30.Transit.Router
