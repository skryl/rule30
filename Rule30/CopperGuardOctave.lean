import Rule30.QuickLogic
import Rule30.CouplerBeat

/-! A passive one-column test at the Quick controller itself.
Only the western half is prescribed. In particular, we impose no
precondition on any of the data or register bits. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false


def Cap (x : Row) (p : Nat) := ∀i≤0,x i=wall p (-i).toNat

def Stable (x : Row) (p d : Nat) := ∀t≤d,Cap (run x t) (p+t)
def Quiet (x : Row) := ∀t,¬Pair x 0 t

variable {x : Row} {p d t : Nat}

theorem Cap.center (h : Cap x p) : x 0=clock p :=
  (h 0 (by omega)).trans (Quick.center p 0)

theorem Cap.phase {q : Nat} (h : Cap x p) (l : p%8=q%8) : Cap x q := by
  intro i b
  rw [h i b,wall,wall,l]

theorem Cap.next (h : Cap x p) (e : p%8=7 → x 1=false) : Cap (step x) (p+1) := by
  let v := (x 1).toNat
  have y : ∀i≤1,x i=Quick.state p v i := by
    intro i l
    by_cases r : i≤0
    · rw [h _ r,Quick.left _ _ r]
    rw [show i=1 by omega,Quick.edge]
    cases u : x 1 <;> simp [v,u]
  have s : p%8=7 → v.testBit 0=false := by
    intro u;rw [show v=0 by simp [v,e u]];rfl
  intro i l
  calc
    step x i = step (Quick.state p v) i := by
      rw [step,step,y _ (by omega),y _ (by omega),y _ (by omega)]
    _ = _ := by rw [Quick.one _ _ s,Quick.left _ _ l]

theorem Cap.stable (h : Cap x p) (r : ∀i<d,(p+i)%8=7 → run x i 1=false) :
    Stable x p d := by
  intro t
  induction t with
  | zero => exact fun _ => h
  | succ t ih => exact fun v => (ih (by omega)).next (r t v)

theorem Cap.first (h : Cap x p) (r : p%8=7) (v : x 1=true) :
    Pair x 0 1 := by
  have u := h.center
  rw [clock,r] at u
  have e := h (-1) (by decide)
  rw [wall,r] at e
  change x 0=false at u
  refine ⟨by decide,u,?_⟩
  change localRule (x (-1)) (x 0) (x 1)=false
  rw [e,u,v]
  decide

theorem Stable.clean (h : Stable x p d) (l : t≤d) : ¬Pair x 0 t := by
  rintro ⟨v,u,b⟩
  rw [(h _ (by omega)).center,clock,decide_eq_false_iff_not] at u b
  omega

theorem Stable.crop (h : Stable x p d) (l : t≤d) : Stable x p t :=
  fun i q => h i (by omega)

theorem shift {n : Nat} (h : Pair (run x n) 0 t) : Pair x 0 (n+t) := by
  obtain ⟨v,l,r⟩ := h
  rw [Pair,show n+t-1=n+(t-1) by omega,run_add,run_add]
  exact ⟨by omega,l,r⟩

theorem Stable.event (h : Stable x p d) (l : (p+d)%8=7) (v : run x d 1=true) :
    FirstPair x 0 (d+1) :=
  ⟨shift ((h d (Nat.le_refl _)).first l v),fun _ r => h.clean (by omega)⟩

theorem unique {u : Nat} (h : FirstPair x 0 t) (k : FirstPair x 0 u) : t=u := by
  have a := Nat.le_of_not_gt (fun v => h.2 _ v k.1)
  have b := Nat.le_of_not_gt (fun v => k.2 _ v h.1)
  omega

end Rule30.Copper.GuardOctave
