import Rule30.CompassBellCrestTempoFieldChoice

/-! One unmodified periodic half-line meets a literal input. Every
finite binary word is accepted unchanged. No prefix installation,
command schedule or output data are supplied. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Restart (Bits)

def code : Encoding where
  left := ⟨List.ofFn fun i : Fin 67 => stamp.testBit (114-i.val),
    by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := w

theorem west (w : Bits) (i : Int) (hi : i<0) :
    code.row w i=stamp.testBit (114-((-i-1).toNat%67)) := by
  simp only [Encoding.row,code,if_pos hi,Period.read,List.length_ofFn,
    List.get_eq_getElem,List.getElem_ofFn,Int.zero_sub]

theorem raw (w : Bits) (i : Nat) : code.row w i=w[i]?.getD false := by
  simp only [Encoding.row,code,if_neg (show ¬(↑i:Int)<0 by omega),Int.sub_zero,show (↑i:Int).toNat=i by omega]
  split
  · rename_i l
    rw [List.getElem?_eq_getElem l]
    rfl
  rename_i l
  rw [List.getElem?_eq_none (by omega)]
  simp [Period.read]

theorem start (w : Bits) : West (code.row w) 0 := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [west _ _ (by omega),show 114-((-(0-115+↑i:Int)-1).toNat%67)=48+((i+19)%67) by omega]
    have e : ∀i : Fin 115,stamp.testBit (48+((i.val+19)%67))=stamp.testBit i.val := by
      decide +kernel
    exact e ⟨i,hi⟩
  intro i hi
  rw [west _ _ (by omega),west _ i (by omega),show (-(i-67)-1).toNat%67=(-i-1).toNat%67 by omega]

theorem West.repeat {x : Row} {j : Int} (p : West x j) (n : Nat) :
    West (run x (8*n)) (j-↑n) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,run,Int.natCast_zero,Int.sub_zero] using p
  | succ n ih =>
    rw [Nat.mul_succ,run_add,show j-↑(n+1)=j-↑n-1 by omega]
    exact ih.next

def stage (w : Bits) (n : Nat) := run (code.row w) (8*(n+1))
def site (n : Nat) : Int := -↑n-1

theorem prepared (w : Bits) (n : Nat) : Valid (stage w n) (site n) := by
  have h := ((start w).repeat n).valid
  rwa [←run_add,←Nat.mul_succ,Int.zero_sub] at h

theorem ordinary (w : Bits) (n : Nat) :
    let x := stage w n
    let j := site n
    let y := stage w (n+1)
    run x 7 (j-1)=(!write x j) ∧ y (site (n+1)+1)=write x j ∧
      different x (Five.Stock.flip x (j+1)) j := by
  have h := prepared w n
  refine ⟨h.pulse,?_,h.1.dispatch⟩
  change run (code.row w) (8*(n+1+1)) _=_
  rw [Nat.mul_succ,run_add,show site (n+1)+1=site n-1+1 by unfold site;omega]
  exact h.1.next

theorem feedback (w : Bits) (n : Nat) :
    let j := site n
    let y := stage w (n+1)
    let z := step (Five.Stock.flip (run (code.row w) (8*(n+1)+7)) (j-1))
    z=Five.Stock.flip y j ∧ different y z (j-1) ∧ Run z (j-1) := by
  have h := prepared w n
  dsimp only
  rw [show stage w (n+1)=run (stage w n) 8 by rw [stage,stage,Nat.mul_succ,run_add],run_add]
  exact ⟨h.feedback.1,h.feedback.2,h.continues⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
