import Rule30.ForwardLoomDepthErase

/-! One ordinary tick before contact, either an east or a west
neighbor can still reverse the eventual outcome. The choice uses
one current cell and requires no knowledge of the contact bit. -/
namespace Rule30.ForwardLoom.Balance
open Scale (detector pin)
open Weave (Script score)

def neighbor (x : Row) (p : Int) := if x p then p-1 else p+1
def changed (x : Row) (p : Int) : Row := fun i => if i=neighbor x p then !(x i) else x i

theorem reversal (x : Row) (p : Int) (h : step x (p-1)=false) :
    step (changed x p) p=(!step x p) ∧
    ∀i<p,step (changed x p) i=step x i := by
  unfold step localRule at h ⊢
  by_cases b : x p=true
  · have a : x (p-1-1)=true := by simpa [b] using h
    have f (i : Int) (l : i≠p-1) : changed x p i=x i := by
      rw [changed,neighbor,if_pos b,if_neg l]
    constructor
    · rw [f p (by omega),f (p+1) (by omega),changed,neighbor,if_pos b,if_pos rfl]
      simp [b]
    intro i l
    rw [f (i-1) (by omega)]
    by_cases g : i=p-1
    · subst i
      rw [Int.sub_add_cancel,f p (by omega),b]
      simp
    rw [f _ g]
    by_cases e : i=p-1-1
    · rw [e,a];simp
    rw [f _ (by omega)]
  have f (i : Int) (l : i≠p+1) : changed x p i=x i := by
    rw [changed,neighbor,if_neg b,if_neg l]
  constructor
  · rw [f p (by omega),f _ (by omega),changed,neighbor,if_neg b,if_pos rfl,
      Bool.eq_false_iff.mpr b]
    simp
  intro i l
  rw [f _ (by omega),f _ (by omega),f _ (by omega)]

theorem keepBelow {x y : Row} {w : Script} {k : Nat} (h : Setup x w k)
    (e : ∀i<pin w,y i=x i) : Setup y w k := by
  refine ⟨⟨Scale.congruent h.1.1 ?_,?_⟩,?_⟩
  · exact fun i _ l => (e _ (by unfold pin;omega)).symm
  · intro i l
    rw [e _ (by unfold pin;omega)]
    exact h.1.2 i l
  intro i l
  have := (Scale.layout w k).1
  rw [e _ (by omega)]
  exact h.2 i l

theorem prepared {x : Row} {w : Script} {k : Nat} (h : Setup (step x) w k) :
    Setup (step (changed x (pin w))) w k ∧
      step (changed x (pin w)) (pin w)=(!step x (pin w)) := by
  have a : step x (pin w-1)=false := by
    rw [show pin w-1=Scale.start w+↑(956:Nat) by unfold pin;omega,h.1.2 _ (by decide)]
    decide +kernel
  have z := reversal x (pin w) a
  exact ⟨keepBelow h z.2,z.1⟩

theorem single (x : Row) (p i : Int) : changed x p i≠x i ↔ i=neighbor x p := by
  unfold changed
  split <;> simp_all

end Rule30.ForwardLoom.Balance
