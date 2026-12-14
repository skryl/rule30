import Rule30.TwiceLow

/-!
For a delayed borrow the entire infinite row at the first result
changes at just the written digit when that input digit is changed.
The second subtraction uses this stored value. This is an equality
of rows, with no assumptions about a decoder outside the row.
-/
namespace Rule30.Twice
open Packet Stride Cert
open Diamond (Digits borrow)
open Forward (put)
open Forward.Cert (edited)

def atFirst (k : Nat) := clock k+204
def cell (k : Nat) := addr k+↑(atFirst k)

theorem borrow_at (p : Digits) (k : Nat) (v : Bool) :
    borrow (alter p k v) true k=borrow p true k := by
  have e (i : Nat) (hi : i≤k) :
      borrow (alter p k v) true i=borrow p true i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [carry_step,carry_step,ih (by omega),alter,if_neg (by omega)]
  exact e k (Nat.le_refl k)

private theorem retained (p : Digits) (k l i : Nat) (hi : i<404) :
    run (seed true p) (time true k) (index true k+edge l-404+i)=
      (code (p (l+k))).testBit i := by
  have h := (orbit true p k).tape l i hi
  rw [show reader.start (index true k) l=index true k+edge l-404 by
    change index true k-404*(↑l+1)=index true k+edge l-404
    unfold edge;omega] at h
  exact h.symm

theorem frame (p : Digits) (k : Nat) :
    Has (run (seed true p) (atFirst k)) (cell k-523) 524
      (snap (p (1+k)) (p k) (borrow p true k)) := by
  have h := guard (orbit true p k)
  simp only [Nat.zero_add] at h
  have z := sound h (delayed _ _ _)
  rw [show elapsed (List.replicate 59 true)=177 by decide +kernel,← run_add,
    show time true k+177=atFirst k by unfold atFirst time;rw [show delay true=27 by rfl];omega,
    show index true k-808+↑(177:Nat)=cell k-523 by
      unfold cell addr index atFirst time;rw [show delay true=27 by rfl];omega] at z
  exact z

theorem replace_first (p : Digits) (k : Nat) (v : Bool) :
    run (seed true (alter p k v)) (atFirst k)=
      put (run (seed true p) (atFirst k)) (cell k) v := by
  have a := frame (alter p k v) k
  rw [borrow_at,show alter p k v (1+k)=p (1+k) by simp [alter],
      show alter p k v k=v by simp [alter]] at a
  have b := (edited (frame p k) 523 v).replace (Nat.le_refl _) (Cert.replace _ _ _ v)
  rw [show cell k-523+↑(523:Nat)=cell k by omega] at b
  funext j
  by_cases inside : cell k-523≤j ∧ j≤cell k
  · let i := (j-(cell k-523)).toNat
    have e := (a i (by unfold i;omega)).symm.trans (b i (by unfold i;omega))
    rwa [show cell k-523+↑i=j by unfold i;omega] at e
  rw [put,if_neg (by omega)]
  by_cases upper : cell k<j
  · apply light_cone
    intro x lo _
    rw [load_high,put,if_neg (by unfold cell at upper;omega)]
  rw [show atFirst k=time true k+177 by
    unfold atFirst time;rw [show delay true=27 by rfl];omega,run_add,run_add]
  apply light_cone
  intro x _ hi
  have bound : x<index true k-404 := by
    unfold cell atFirst addr at inside upper
    unfold index time
    rw [show delay true=27 by rfl]
    omega
  obtain ⟨l,i,lt,e⟩ := locate (x-index true k) (by omega)
  have nonzero : l+k≠k := by unfold edge at e;omega
  rw [show x=index true k+edge l-404+i by omega,retained _ _ _ _ lt,
      retained _ _ _ _ lt,alter,if_neg nonzero]

theorem continue_from (p : Digits) (k : Nat) (v : Bool) (t : Nat) :
    run (put (run (seed true p) (atFirst k)) (cell k) v) t=
      run (seed true (alter p k v)) (atFirst k+t) := by
  rw [← replace_first,run_add]

end Rule30.Twice
