import Rule30.ForwardLoomSeamObstruction

/-! The phase difference survives an arbitrary number of real
unmarked commands. Both runs can be completely silent over the
whole period used to contradict a proposed escorting clock. -/
namespace Rule30.ForwardLoom.Strip
open Seam

def revisedPrefix (k j r : Nat) := (streak k j++[true])++zeros r

theorem revised_waiting (k j r : Nat) :
    Prefix (revisedPrefix k j r) true (k+1) :=
  ((arrives k j).snoc (b:=true) rfl).waiting r

theorem revised_shape (k j r : Nat) :
    20*(revisedPrefix k j r).length=contact k j+(40*r+15) := by
  simp [revisedPrefix,streak_length,zeros,contact];omega

theorem old_shape (k j r : Nat) :
    20*(streak k (j+r)++[false]).length=contact k j+(40*r+15) := by
  simp [streak_length,contact];omega

theorem split_new {j r m : Nat} (k l : Nat) (h : j+r≤m) :
    revised k j m l=revisedPrefix k j r++unreadAfter (j+r) m l := by
  have f : zeros (m-j)=zeros r++zeros (m-(j+r)) := by
    rw [←block,show r+(m-(j+r))=m-j by omega]
  rw [revised,revisedPrefix,unreadAfter,f]
  simp [List.append_assoc]

theorem split_old {j r m : Nat} (k l : Nat) (h : j+r≤m) :
    laterInput k m l=(streak k (j+r)++[false])++unreadAfter (j+r) m l := by
  rw [splitAt k (j+r) m l h,List.append_assoc,List.singleton_append]
  rfl

theorem opposite {k j r m l : Nat} (h : j+r≤m) :
    let x := run (seed (laterInput k m l)) (contact k j)
    let s := 40*r+15
    run x s 2=true ∧ run (changeOne x) s 2=false := by
  let v := unreadAfter (j+r) m l
  have a := (low_phase k (j+r)).phase_at v
  have b := (revised_waiting k j r).phase_at v
  rw [frameAt,seen,old_shape,←split_old k l h,run_add] at a
  rw [frameAt,seen,revised_shape,←split_new k l h,run_add] at b
  dsimp only
  rw [(substitute k j m l (by omega)).2]
  exact ⟨by simpa using a,by simpa using b⟩

end Rule30.ForwardLoom.Strip
