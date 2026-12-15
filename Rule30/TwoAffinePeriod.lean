import Rule30.TwoAffineChoiceTime

/-! A lower bound on any layout, even if it may re-encode each input.
Only starting label 0 with Y zero is needed for the obstruction. -/
namespace Rule30.Two.Affine
set_option Elab.async false

open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three

/-- Repeat a certificate any integral number of times. -/
def tile {Q : Type} {d : Nat} (z : Plan Q d) (e : Nat) : Plan Q e :=
  fun j => z (Schedule.loc d j.val)

theorem Valid.tile_of {Q : Type} {d e : Nat} {z : Plan Q d} {p : Q → Instr Q}
    (v : Valid p z) (h : d+1 ∣ e+1) : Valid p (tile z e) := by
  intro j q a b
  have t : tile z e (Schedule.loc e (j.val+1))=phase z (j.val+1) := by
    unfold tile phase
    congr 1
    apply Fin.ext
    exact Nat.mod_mod_of_dvd (j.val+1) h
  rw [t]
  exact v.all j.val q a.val b.val

namespace Choice
variable {d : Nat} {z : Plan (Fin 13) d}

theorem blocks (k x : Nat) :
    after (start 0 (x+k) 0) (6*k)=start 0 x 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (6*k) 6,after_add,loop]
    simpa using ih

theorem flash (k : Nat) : after (start 0 k 0) (6*(k+1))=start 1 0 0 := by
  have h := blocks k 0
  rw [Nat.zero_add] at h
  rw [Nat.mul_succ,after_add,h,loop]
  rfl

theorem residue (n : Nat) :
    after (start 0 (n/6) 0) n=after (start 0 0 0) (n%6) := by
  have h := blocks (n/6) 0
  rw [Nat.zero_add] at h
  conv => lhs;arg 2;rw [←Nat.div_add_mod n 6]
  rw [after_add,h]

theorem label (j : Nat) (h : j<6) :
    (after (start 0 0 0) j).pc.val=2*j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [after,iterateSource,step,start,source] <;> rfl

def Covers (z : Plan (Fin 13) d) :=
  ∀ x, ∃ a b q, active z a b q 0 ∧ before z a b q 0=start 0 x 0

theorem reaches (v : Valid source z) (u : Covers z) (x n : Nat)
    (l : ¬stopped source (after (start 0 x 0) n)) :
    ∃ q : State, q≠2 ∧ ((phase z n).frame q).pc=(after (start 0 x 0) n).pc := by
  obtain ⟨a,b,q,h,e⟩ := u x
  have eq (i : Nat) (g : ¬stopped source (after (start 0 x 0) i)) :
      active z a b q i ∧ before z a b q i=after (start 0 x 0) i := by
    induction i with
    | zero => exact ⟨h,e⟩
    | succ i ih =>
      rw [after_add] at g ⊢
      have f : ¬stopped source (after (start 0 x 0) i) := by
        intro r
        apply g
        change stopped source (iterateSource (step source) (after (start 0 x 0) i) 1)
        rw [Two.fixed r 1];exact r
      obtain ⟨a,b⟩ := ih f
      have r := (v.progress a).2
      rw [b] at r
      split at r
      · exact False.elim (g r)
      exact ⟨r.1,r.2.symm⟩
  obtain ⟨a1,b1⟩ := eq n l
  exact ⟨_,a1.1,congrArg Config.pc b1⟩

private theorem aligned (z : Plan (Fin 13) d) (n : Nat) :
    phase z (n*(d+1))=phase z 0 := by
  unfold phase
  congr 1
  apply Fin.ext
  simp [Schedule.loc]

private theorem two (f : State → Fin 13) {u v w : State}
    (a : u≠2) (b : v≠2) (c : w≠2) (r : (f u).val=0) (s : (f v).val=1) :
    (f w).val≤1 := by
  have k : u≠v := by intro e;rw [e] at r;omega
  have pair : ∀ i : State, i≠2 → i=0 ∨ i=1 := by decide
  have t : w=u ∨ w=v := by
    rcases pair u a with rfl|rfl <;> rcases pair v b with rfl|rfl <;>
      rcases pair w c with rfl|rfl <;> simp_all
  rcases t with rfl|rfl <;> omega

theorem necessary (v : Valid source z) (u : Covers z) : 6 ∣ d+1 := by
  obtain ⟨q,a,r⟩ := reaches v u 0 0 (early _ _ _ (by decide))
  have l : ¬stopped source (after (start 0 d 0) (6*(d+1))) := by
    rw [flash]
    exact early_zero _ 0 (by decide)
  obtain ⟨p,b,s⟩ := reaches v u d _ l
  rw [aligned,flash] at s
  have g : ¬stopped source (after (start 0 ((d+1)/6) 0) (d+1)) := by
    rw [residue]
    exact early _ _ _ (by omega)
  obtain ⟨j,c,h⟩ := reaches v u _ _ g
  have e : phase z (d+1)=phase z 0 := by simpa using aligned z 1
  rw [e,residue] at h
  have w := two (fun i => ((phase z 0).frame i).pc) a b c
    (congrArg Fin.val r) (congrArg Fin.val s)
  dsimp only at w
  rw [h,label _ (by omega)] at w
  omega

theorem possible : Covers (d:=5) plan := by
  intro x
  exact ⟨x,0,0,⟨show (0:State)≠2 by decide,rfl⟩,initial 0 x 0⟩

theorem periods (d : Nat) :
    (∃ z : Plan (Fin 13) d, Valid source z ∧ Covers z) ↔ 6 ∣ d+1 := by
  constructor
  · rintro ⟨z,v,u⟩
    exact necessary v u
  intro h
  refine ⟨tile (d:=5) plan d,valid.tile_of h,?_⟩
  intro x
  obtain ⟨a,b,q,g,e⟩ := possible x
  exact ⟨a,b,q,g,e⟩

end Choice

end Rule30.Two.Affine
