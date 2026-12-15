import Rule30.WatchHeadCanalCommonSamples

/-! Two independent singleton input sites determine whether the
first positive candidate occurs at the first visit to phase zero,
at its second visit, or never. The row width and the entire
western side are fixed before either bit is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
open Watched.Control.Motion.Vault (Ray.walk)
open Compass.Pulse (Word)
open Ruler (frame)

def tape (a b : Bool) := [a,false,b]
def roof (w : Word) := Ray.walk 0x8131 (2*launch 0 w)
def fuel (w : Word) := 0x5f50982f329c+2^48*roof w
def board (n : Nat) (a b : Bool) := lay (site n) 0 (fuel (tape a b))
def code (n : Nat) := encode (fun _ => site n) fuel

variable (n : Nat) (a b : Bool)

theorem placed : (code n).row (tape a b)=board n a b := encoded _ _ _

theorem physical : fuel (tape a b)=0x92a85f50982f329c+2^59*(!a).toNat+2^48*b.toNat := by
  cases a <;> cases b <;> decide +kernel

theorem earlier : board n true b=flip (board n false b) (site n+60) := by
  rw [board,board,show site n+60=site n+1+↑(59:Nat) by omega,complement,physical,physical]
  cases b <;> rfl

theorem later : board n a true=flip (board n a false) (site n+49) := by
  rw [board,board,show site n+49=site n+1+↑(48:Nat) by omega,complement,physical,physical]
  cases a <;> rfl

theorem installed : Fast.Top (board n a b) (site n+49) (roof (tape a b)) := by
  intro i
  rw [board,show site n+49+↑i=site n+1+↑(48+i:Nat) by omega,upper,fuel,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 0x5f50982f329c<2^48),if_neg (by omega),
    Nat.add_sub_cancel_left]

def sender (n : Nat) (a b : Bool) : Fast.Clock where
  x := board n a b
  d := site n+62
  P := 2
  E := launch 0 (tape a b)
  B := fun j => witness (site n) (site n+62) (2^(j+1))
  H := Fast.Top.returns (k:=13) (installed n a b) (by cases a <;> cases b <;> decide +kernel)
  L := by
    intro j
    rw [←Nat.pow_succ']
    exact (lower (site n) 0 (fuel (tape a b))).changed (site n+62) _

theorem focus :
    (sender n a b).tap 1=site n+60 ∧ (sender n a b).tap 7=site n+49 := by
  constructor
  · rw [show site n+60=site n+49+↑(11:Nat) by omega]
    apply (sender n a b).locate ((installed n a b).higher 11) 1
    rw [show (sender n a b).P=2 by rfl]
    cases a <;> cases b <;> decide +kernel
  apply (sender n a b).locate (installed n a b) 7
  rw [show (sender n a b).P=2 by rfl]
  cases a <;> cases b <;> decide +kernel

theorem pin : board n a b (site n+60)=(!a) ∧ run (board n a b) 54 (site n+103)=b := by
  rw [show site n+60=site n+49+↑(11:Nat) by omega,installed,
    show site n+103=site n+49+↑(54:Nat)+↑(0:Nat) by omega]
  refine ⟨by cases a <;> cases b <;> decide +kernel,?_⟩
  exact ((installed n a b).run 54 0).trans (by cases a <;> cases b <;> decide +kernel)

theorem header : (sender n a b).table 1 (sender n a b).x=[true] := by
  apply List.ext_getElem
  · simp [Fast.Clock.table]
  intro i hi hj
  have g : i=0 := by simp at hj;omega
  subst i
  simp only [Fast.Clock.table,List.getElem_ofFn]
  change frame (board n a b) 1 (site n+62+1+↑(0:Nat))=true
  rw [show site n+62+1+↑(0:Nat)=site n+49+↑(14:Nat) by omega]
  exact ((installed n a b).run 1 14).trans (by cases a <;> cases b <;> decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
