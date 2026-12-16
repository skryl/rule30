import Rule30.QuickLibrarySteerDuetResult

namespace Rule30.Quick.Seven.Library.Steer.Duet
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000

/-! Both symbols can arrive on exactly the same tick, with
the entire western half-line through site zero identical through
that tick. The data are genuinely in the approaching packet. -/

def slowSite (n : Nat) : Int := 543+585*↑n
def fastSite (n : Nat) : Int := 680+722*↑n
def due (n : Nat) := 2303+2470*n

variable {x y : Row} {j : Int} {s b : Bool} {t n : Nat}

theorem tied (a : Send x (fastSite n) false) (c : Send y (slowSite n) true) :
    First x false (due n) ∧ First y true (due n) := by
  have f := a.first ⟨10,by decide⟩ (35+38*n) (by
    change fastSite n=↑(5+10+19*(35+38*n):Nat);unfold fastSite;omega)
  have g := c.first ⟨2,by decide⟩ (60+65*n) (by
    change slowSite n=↑(1+2+9*(60+65*n):Nat);unfold slowSite;omega)
  change First x false (65*(35+38*n)+28) at f
  change First y true (38*(60+65*n)+23) at g
  rw [show 65*(35+38*n)+28=due n by unfold due;omega] at f
  rw [show 38*(60+65*n)+23=due n by unfold due;omega] at g
  exact ⟨f,g⟩

theorem shared (a : First x s t) (b : First y b t) (g : ∀i≤0,x i=y i)
    (u : Nat) (p : u≤t) (i : Int) (l : i≤0) : run x u i=run y u i := by
  induction u generalizing i with
  | zero => exact g i l
  | succ u ih =>
    have f (j : Int) (v : j<0) : run x (u+1) j=run y (u+1) j := by
      rw [run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ (by omega),
        ih (by omega) _ (by omega)]
    by_cases w : i<0
    · exact f i w
    rw [show i=0 by omega]
    have d := f (-137) (by decide)
    by_cases e : u+1<t
    · have q := a.2 _ e
      have r := b.2 _ e
      unfold read at q r
      split at q
      · rename_i u
        split at r
        · rename_i v
          exact u.symm.trans (d.trans v)
        contradiction
      contradiction
    rw [show u+1=t by omega] at d ⊢
    have q := a.1
    have r := b.1
    unfold read at q r
    by_cases u : run x t (-137)=run x t 0
    · rw [if_pos u] at q;contradiction
    by_cases v : run y t (-137)=run y t 0
    · rw [if_pos v] at r;contradiction
    exact (Bool.eq_not_of_ne (Ne.symm u)).trans
      ((congrArg Bool.not d).trans (Bool.eq_not_of_ne (Ne.symm v)).symm)

theorem same (a : Send x (fastSite n) false) (c : Send y (slowSite n) true)
    (u : Nat) (p : u≤due n) (i : Int) (l : i≤0) : run x u i=run y u i := by
  apply shared (tied a c).1 (tied a c).2 _ u p i l
  intro k w
  rw [a.below _ (by unfold fastSite;omega),c.below _ (by unfold slowSite;omega)]
  unfold wall base fastSite slowSite
  congr 2;omega

theorem dataBit (a : Send x (fastSite n) false) (c : Send y (slowSite n) true) :
    run x (due n) 1=true ∧ run y (due n) 1=false := by
  have f := a.repeats (35+38*n)
  have g := c.repeats (60+65*n)
  change Send (run x (65*(35+38*n))) (fastSite n-↑(19*(35+38*n):Nat)) false at f
  change Send (run y (38*(60+65*n))) (slowSite n-↑(9*(60+65*n):Nat)) true at g
  rw [show fastSite n-↑(19*(35+38*n):Nat)=15 by unfold fastSite;omega] at f
  rw [show slowSite n-↑(9*(60+65*n):Nat)=3 by unfold slowSite;omega] at g
  have q := f.trace 28 (by decide) 88 (by decide +kernel)
  have r := g.trace 23 (by decide) 51 (by decide +kernel)
  rw [show (15:Int)-↑(2*period false:Nat)+↑(28:Nat)+↑(88:Nat)=1 by decide,
    ←run_add,show 65*(35+38*n)+28=due n by unfold due;omega] at q
  rw [show (3:Int)-↑(2*period true:Nat)+↑(23:Nat)+↑(51:Nat)=1 by decide,
    ←run_add,show 38*(60+65*n)+23=due n by unfold due;omega] at r
  exact ⟨q.symm,r.symm⟩

end Rule30.Quick.Seven.Library.Steer.Duet
