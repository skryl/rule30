import Rule30.QuickStopCadenceBook

/-! The same periodic backgrounds and 61-cell patch format
work for all finite certificates. Each tape bit is also present
literally at site 51 plus its zero-based index. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word before)

def encoding : Encoding where
  left := code.left
  right := code.right
  start _ := -4
  data w := List.ofFn fun i : Fin 61 => row w (-4+↑i.val)

theorem small (w : Word) (l : w.length≤5) : seed w<2^56 := by
  have g := (valid l).1
  rw [Nat.shiftRight_eq_div_pow] at g
  have m := bounds w
  have e := Nat.pow_le_pow_right (by decide : 0<2) (show w.length+1≤6 by omega)
  omega

theorem encoded (w : Word) (l : w.length≤5) : encoding.row w=row w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i< -4
  · rw [if_pos (show i<encoding.start w from lo)]
    let j := (-4-i-1).toNat
    have h : encoding.left.read (encoding.start w-i-1).toNat=background j := by
      simp only [encoding,code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+5:Nat) by unfold j;omega,row,seedRow,Decade.west]
    rfl
  rw [if_neg (show ¬i<encoding.start w from lo)]
  have d : (encoding.data w).length=61 := by simp only [encoding,List.length_ofFn]
  have s : encoding.start w= -4 := rfl
  dsimp only
  split
  · simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -4+↑(i-(-4)).toNat=i by omega]
  next h =>
    rw [d,s] at h
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [row,seedRow,Decade.east,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (small w l) (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem stored (w : Word) (j : Nat) :
    (number w).testBit j=(w++[true])[j]?.getD false := by
  induction w generalizing j with
  | nil =>
    cases j
    · rfl
    case succ j =>
      rw [number,Nat.testBit_succ]
      simp
  | cons b w ih =>
    rw [number]
    cases j
    · rw [Nat.testBit_zero]
      cases b <;> simp
    case succ j =>
      rw [Nat.testBit_succ,show (2*number w+b.toNat)/2=number w by
        cases b <;> simp <;> omega,ih]
      rfl

theorem literal (w : Word) (l : w.length≤5) (j : Nat) :
    encoding.row w (51+↑j)=(w++[true])[j]?.getD false := by
  rw [encoded w l,row,show (51:Int)+↑j=1+↑(50+j:Nat) by omega,
    east _ (51+j) _ (by omega),←stored,←(valid l).1,Nat.testBit_shiftRight]

theorem load (w : Word) (l : w.length≤5) : Rel 9 (start w) (encoding.row w) := by
  rw [encoded w l]
  exact (valid l).2

def sim : Simulation (@CTS.next Triplet.program) CTS.halted Signal.now.alarm where
  Rel := Rel 9
  finish := by
    intro c x h d
    have a : Triplet.ended c 0 := ⟨fun _ l => by omega,d⟩
    exact ⟨32,(h.warm.armed.spot .now 32).mpr
      ⟨_,h.warm.first (h.finish a).1,by
        have v : choice x 0=2 := h.stopped d
        change 32=11*(0+choice x 0)+10
        rw [v]⟩⟩
  advance := by
    intro c x h d
    refine ⟨22,by decide,h.step d,?_⟩
    intro t l g
    obtain ⟨j,e,u⟩ := (h.warm.armed.spot .now t).mp g
    change t=11*j+10 at u
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · exact Bool.false_ne_true (h.warm.wait.symm.trans e.1)
    exact Bool.false_ne_true ((h.warm.reset (h.held d).2.1).wait.symm.trans e.1)

end Rule30.Quick.Stop.Free.Port.Cadence
