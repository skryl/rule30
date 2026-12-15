import Rule30.CyclicBankKeys

/-! The fixed six-site clock pulses at offset two on every visit.
An absent high record has two intrinsic detectors, one spatial
and one temporal. Both exclude all other ticks for arbitrary
neighboring records. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def detector : Detector := ⟨240,[false,false,false,false,false],by decide⟩

theorem hits (x : Row) : detector.fires x ↔ clear (seen x 0)=true := by
  simp only [clear,seen,Nat.zero_add,run,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · intro h
    exact ⟨⟨⟨⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩⟩,h ⟨2,by decide⟩⟩,h ⟨3,by decide⟩⟩,h ⟨4,by decide⟩⟩
  rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ i
  have l : i.val<5 := i.isLt
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 by omega) with r|r|r|r|r <;>
    rcases i with ⟨j,k⟩ <;> change j=_ at r <;> subst j
  · exact a
  · exact b
  · exact c
  · exact d
  exact e

theorem tableAt (s : Bank) (n q : Nat) (l : q<272) :
    let x := row s
    let t := 272*n+q
    key (seen x t)=decide (q=2) ∧
    (detector.fires (run x t) ↔ q=4 ∧ active (s n)=true) := by
  have h := picture.valid s n q 0
  have k := (table ⟨q,l⟩ (s (index n q))).1
  have a := (table ⟨q,l⟩ (s (index n q))).2.1
  dsimp only [key,clear] at k a
  rw [←h 186 l (by decide) (by decide) (by decide) (by decide),
    ←h 187 l (by decide) (by decide) (by decide) (by decide),
    ←h 188 l (by decide) (by decide) (by decide) (by decide),
    ←h 189 l (by decide) (by decide) (by decide) (by decide),
    ←h 190 l (by decide) (by decide) (by decide) (by decide),
    ←h 191 l (by decide) (by decide) (by decide) (by decide)] at k
  rw [←h 240 l (by decide) (by decide) (by decide) (by decide),
    ←h 241 l (by decide) (by decide) (by decide) (by decide),
    ←h 242 l (by decide) (by decide) (by decide) (by decide),
    ←h 243 l (by decide) (by decide) (by decide) (by decide),
    ←h 244 l (by decide) (by decide) (by decide) (by decide)] at a
  dsimp only
  refine ⟨k,?_⟩
  rw [hits]
  change clear (seen (row s) (272*n+q))=true ↔ _
  rw [clear,a,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right (fun e => by rw [index,if_pos (by omega)])

theorem temporalAt (s : Bank) (n q : Nat) (l : q<272) :
    notice (seen (row s) (272*n+q))=true ↔ q=2 ∧ active (s n)=true := by
  have h := (table ⟨q,l⟩ (s (index n q))).2.2
  have a (k : Nat) (v : k≤5) := picture.valid s n q k 241 l v (by decide) (by decide) (by omega)
  dsimp only [notice] at h
  rw [←a 0 (by decide),←a 1 (by decide),←a 2 (by decide),
    ←a 3 (by decide),←a 4 (by decide),←a 5 (by decide)] at h
  rw [notice,h,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right (fun e => by rw [index,if_pos (by omega)])

theorem timing (s : Bank) (t : Nat) :
    (key (seen (row s) t)=true ↔ t%272=2) ∧
    (detector.fires (run (row s) t) ↔ t%272=4 ∧ active (s ↑(t/272))=true) ∧
    (notice (seen (row s) t)=true ↔ t%272=2 ∧ active (s ↑(t/272))=true) := by
  have a := tableAt s (t/272) (t%272) (by omega)
  have b := temporalAt s (t/272) (t%272) (by omega)
  dsimp only at a
  rw [Nat.div_add_mod] at a b
  exact ⟨by rw [a.1,decide_eq_true_eq],a.2,b⟩

end Rule30.CyclicBank
