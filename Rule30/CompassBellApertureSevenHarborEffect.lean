import Rule30.CompassBellApertureSevenHarborSync

/-!
One physical bit flip at site 3 reverses every subsequent stationary
report choice. It has the same observable effect as redirecting a
single generated instruction at the corresponding binary head.
-/
namespace Rule30.Watched.Control.Seven.Edge.Harbor
open Spring (swap unedited)
open Well (setup scanner Fires choose)

variable {s : Row} {b : Bool}

theorem Ready.edited (h : Ready s b) (n : Nat) :
    let q := flip (run s (due n)) 3
    ¬detector.fires (step q) ∧ Ready (run q 2) (out s n) := by
  have a := (h.all unedited n).visit true
  rw [normal,←run_add] at a
  have m := a.2.1 14 (by decide)
  rw [readAt,if_pos rfl,←run_add] at m
  refine ⟨fun k => (by decide : 14≠13) ((m.mp k).1),?_⟩
  rw [h.output,←show Twist.next swap (Spring.expect swap b unedited n ^^ true)=
      Spring.expect swap b unedited n by cases Spring.expect swap b unedited n <;> rfl]
  exact a.2.2

theorem Ready.effect (h : Ready s b) (r k : Nat) :
    let q := flip (run s (due r)) 3
    run q (15*(k+1)) 3= !(out s (r+1+k)) := by
  let q := flip (run s (due r)) 3
  have f := (h.edited r).2
  have a : out (run q 2) k= !(out s (r+1+k)) := by
    induction k with
    | zero => rw [f.output,Nat.add_zero,h.turn];simp [Spring.expect]
    | succ k ih => rw [f.turn,←Nat.add_assoc,h.turn,ih]
  rw [out,due,←run_add,show 2+(15*k+13)=15*(k+1) by omega] at a
  exact a

theorem Ready.opposite (h : Ready s b) (r : Nat) :
    let σ := setup swap
    let y := iterateSource CTS.next (Well.initial σ b)
    let z := flip (run s (due r)) 3
    ∃ i, (Well.tape σ b).length≤i ∧ Fires σ (out s r) (y i) ∧
      ∃ t : Nat → Nat, (∀ n m,n<m → t n<t m) ∧
        let q := iterateSource CTS.next (choose σ (out s r) true (y i))
        (∀ k,
          let v := run z (15*(k+1)) 3
          v= !(out s (r+1+k)) ∧ Fires σ v (q (t k))) ∧
        (∀ j,(scanner σ).Mark (q j) ↔ ∃ k,t k=j ∧ out s (r+1+k)=false) ∧
        (∀ u,0<u → (detector.fires (run z u) ↔
          ∃ k,u=15*(k+1) ∧ (scanner σ).Mark (q (t k)))) := by
  let z := flip (run s (due r)) 3
  obtain ⟨i,p,l,t,g,m,w⟩ := Well.opposite b r
  rw [←h.link] at l m w
  refine ⟨i,p,l,t,g,?_,w,?_⟩
  · intro k
    refine ⟨h.effect r k,?_⟩
    rw [h.effect r k,←(m k).1]
    exact (m k).2
  intro u a
  obtain ⟨d,f⟩ := h.edited r
  by_cases b : u=1
  · subst u
    exact iff_of_false d (by rintro ⟨k,h,_⟩;omega)
  have a := f.every (u-2)
  rw [←run_add,show 2+(u-2)=u by omega] at a
  rw [a]
  apply exists_congr
  intro k
  rw [(m k).2.mark,(m k).1,←h.effect r k,out,due,←run_add,
    show 2+(15*k+13)=15*(k+1) by omega]
  exact and_congr (by omega) Iff.rfl

end Rule30.Watched.Control.Seven.Edge.Harbor
