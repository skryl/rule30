import Rule30.TransitInstructionPacked
import Rule30.TransitSync

/-!
Every right-moving pair far enough before a moving left edge executes
all 64 ordered pairs of instructions on all four raw inputs. This first
version permits an arbitrary right half-line and a local clock phase.
-/
namespace Rule30.Transit.Instruction
open Sync (wall width Fit)
open Center (Edge)
open Ruler

namespace Packed
variable {w i n : Nat} {v : Block} {f g : Op}

private theorem fold_hit (h : (fold w n).testBit i=true) :
    ∃ z, w.testBit (i+32*z)=true := by
  induction n generalizing w with
  | zero =>
    rw [fold,Nat.testBit_and,Bool.and_eq_true] at h
    exact ⟨0,h.1⟩
  | succ n ih =>
    rw [fold] at h
    obtain ⟨z,u⟩ := ih h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at u
    rcases u with l | r
    · exact ⟨z,l⟩
    exact ⟨2^n+z,by rwa [show i+32*(2^n+z)=32*2^n+(i+32*z) by omega]⟩

private theorem phase_hit (h : (diagonals v f g n).testBit i=true) :
    ∃ s, s<n ∧ 32-2*s≤i ∧ (window (wall s) v f g).testBit (i-(32-2*s))=true := by
  induction n with
  | zero => simp [diagonals] at h
  | succ n ih =>
    rw [diagonals,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at h
    rcases h with l | r
    · obtain ⟨s,u,y,z⟩ := ih l
      exact ⟨s,by omega,y,z⟩
    rw [Bool.and_eq_true,decide_eq_true_eq] at r
    exact ⟨n,by omega,r⟩

theorem hit (p b : Nat) (hb : b<2) (v : Block) (f g : Op) :
    ∃ d, (window (wall (p+d)) v f g).testBit (b+2*d) = true := by
  let k := (b+32-2*(p%16))%32
  have small : k<32 := by unfold k;omega
  have yes : seen v f g = Plan.Packed.ones 32 :=
    checked v.a v.b f.a f.b f.c g.a g.b g.c
  have view := congrArg (fun w : Nat => w.testBit k) yes
  simp only [seen,Plan.Packed.ones_bit,decide_eq_true small] at view
  obtain ⟨z,q⟩ := fold_hit view
  obtain ⟨s,lim,ge,h⟩ := phase_hit q
  let i := k+32*z-(32-2*s)
  let d := i/2
  have eq : i=b+2*d := by unfold d i k;omega
  have mod : (p+d)%16=s%16 := by unfold i k at eq;omega
  have w : wall (p+d)=wall s := by rw [wall,wall,mod]
  exact ⟨d,by rwa [w,← eq]⟩

end Packed

variable {x : Row} {a j : Int} {t p b : Nat}

theorem crossing (e : Edge x a) (fit : Fit x a t p width)
    (u : j+2*t=a+b) (lt : b<2) (v : Block) (f g : Op) :
    ∃ d, b+2*d+22≤width ∧ Pair (frame x (t+d)) j 5 v f g := by
  obtain ⟨d,hit⟩ := Packed.hit p b lt v f g
  obtain ⟨small,h⟩ := Packed.realize hit
  refine ⟨d,small,h ?_⟩
  have copy := fit.after e (Nat.le_refl _) d
  intro k le
  rw [← copy _ (by omega),frame]
  congr 1
  omega

theorem front (e : Edge x a) (far : j+196608≤a) (v : Block) (f g : Op) :
    ∃ t : Nat, a≤j+2*t ∧ j+2*t+22≤a+width ∧ Pair (frame x t) j 5 v f g := by
  let t := ((a-j+1)/2).toNat
  let b := (j+2*t-a).toNat
  have late : 98304≤t := by unfold t;omega
  have small : b<2 := by unfold b t;omega
  obtain ⟨p,h⟩ := Sync.synchronized e late
  obtain ⟨d,u,q⟩ := crossing (j:=j) e h (by unfold b t;omega) small v f g
  exact ⟨_,by unfold b t at *;omega,by unfold b t at *;omega,q⟩

end Rule30.Transit.Instruction
