import Rule30.RoutingSync

/-! A schedule of actual high cells before a known block.
One 010 in the next row fixes the west of the preceding row.
The middle cell of each 010 is itself a high on the path.
Only the final row is specified, even when the actual orbit
begins halfway through the certificate. -/
namespace Rule30.Penta.Toll.Swift.Trail
open Packet Plan.Packed Routing.Sync
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {x : Row} {j : Int} {a b n m p k : Nat} {ps : List Nat}

def valid (m b : Nat) : Nat → Nat → List Nat → Bool
  | w, n, [] => decide (n≤m) && agree m w b
  | w, n, p::rest =>
    let u := update 1 w
    decide (n≤p) && agree 3 (u >>> p) 2 && valid m b u (p+3) rest

def row (j : Int) (a : Nat) : Row := fun i => a.testBit (i-j).toNat

theorem word (j : Int) (a n : Nat) : Has (row j a) j n a := by
  intro i _
  rw [row,show (j+↑i-j).toNat=i by omega]

theorem three (e : agree 3 (a >>> p) 2=true) (h : Has x j (p+3) a) :
    Mark x (j+p) := by
  have q : Has x (j+p) 3 (a >>> p) := by
    intro i l
    rw [Nat.testBit_shiftRight,h _ (by omega)]
    congr 1;omega
  have u := q.replace (Nat.le_refl _) e
  have a0 := u 0 (by decide)
  have a1 := u 1 (by decide)
  have a2 := u 2 (by decide)
  simp only [Int.natCast_zero,Int.add_zero] at a0
  exact ⟨a0.symm,a1.symm,a2.symm⟩

theorem back (e : agree 3 (update 1 a >>> p) 2=true)
    (h : Has (step x) (j+1) (p+3) (update 1 a)) : Has x j p a := by
  have v : Has (slide (row j a) 1) j (p+3) (update 1 a) := by
    intro i l
    have d := ((word j a (p+5)).after (m:=p+3) 1 (by omega)) i l
    rw [slide,show j+↑i+↑(1:Nat)=j+↑(1:Nat)+↑i by omega]
    exact d
  have g : Strip (slide (row j a) 1) (slide x 1) (slide x 1) j (j+p+3) := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro i l u
    have y := (h (i-j).toNat (by omega)).symm.trans (v (i-j).toNat (by omega))
    rw [show j+1+↑(i-j).toNat=i+1 by omega,show j+↑(i-j).toNat=i by omega] at y
    exact y
  have f := undo g (three e v) (by omega)
  intro i l
  rw [f.base _ (by omega) (by omega)]
  exact word _ _ _ i l

theorem earlier (e : valid m b a n ps=true)
    (h : Has (run x ps.length) (j+ps.length) m b) : Has x j n a := by
  induction ps generalizing j n a x with
  | nil =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
    simp only [List.length_nil,run,Int.natCast_zero,Int.add_zero] at h
    have r := h.replace (m:=m) (b:=a) (Nat.le_refl _) (beq_iff_eq.mpr (beq_iff_eq.mp e.2).symm)
    exact fun i l => r i (by omega)
  | cons p ps ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
    have t := back e.1.2 (x:=x) (j:=j) (ih e.2 (by
      change Has (run (run x 1) ps.length) _ _ _
      rw [←run_add,Nat.add_comm 1,show j+1+↑ps.length=j+↑(ps.length+1:Nat) by omega]
      exact h))
    exact fun i l => t i (by omega)

theorem endBound (e : valid m b a n ps=true) : n≤m := by
  induction ps generalizing n a with
  | nil =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
    exact e.1
  | cons p ps ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
    have v := ih e.2
    omega

theorem read (e : valid m b a n ps=true) (l : k<ps.length)
    (h : Has (run x (ps.length-(k+1))) (j+↑(ps.length-(k+1):Nat)) m b) :
    ps[k]+3≤m ∧ x (j+ps[k]+1)=true := by
  induction ps generalizing a n k with
  | nil => simp at l
  | cons p ps ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
    cases k with
    | zero =>
      rw [List.length_cons,Nat.add_sub_cancel] at h
      exact ⟨endBound e.2,(three e.1.2 (earlier e.2 h)).2.1⟩
    | succ k =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub] at h
      exact ih e.2 (by simpa using l) h

end Rule30.Penta.Toll.Swift.Trail
