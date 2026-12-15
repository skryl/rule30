import Rule30.WatchHeadCanalPriorityDecision

/-! All eight three-letter tapes occupy exactly three independent
cells. The rest of the initial row is fixed. The middle cell is a
real Queue tap although its command is never marked. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
open Compass.Pulse (Word)
open Ruler (frame)

def tape (a b c : Bool) : Word := [a,b,c]
def roof (a b c : Bool) := 0x39d739ac6+2^14*a.toNat+2^5*b.toNat+c.toNat
def fuel (a b c : Bool) := 0x62160b51329c+2^47*roof a b c
def board (n : Nat) (a b c : Bool) := lay (site n) 0 (fuel a b c)
def code (n : Nat) := encode (fun _ => site n)
  (fun w => fuel (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false))

variable (n : Nat) (a b c : Bool)

theorem placed : (code n).row (tape a b c)=board n a b c :=
  encoded _ _ _

theorem firstCell : board n true b c=flip (board n false b c) (site n+62) := by
  rw [board,board,show site n+62=site n+1+↑(61:Nat) by omega,complement]
  cases b <;> cases c <;> rfl

theorem middleCell : board n a true c=flip (board n a false c) (site n+53) := by
  rw [board,board,show site n+53=site n+1+↑(52:Nat) by omega,complement]
  cases a <;> cases c <;> rfl

theorem lastCell : board n a b true=flip (board n a b false) (site n+48) := by
  rw [board,board,show site n+48=site n+1+↑(47:Nat) by omega,complement]
  cases a <;> cases b <;> rfl

theorem installed : Fast.Top (board n a b c) (site n+48) (roof a b c) := by
  intro i
  rw [board,show site n+48+↑i=site n+1+↑(47+i:Nat) by omega,upper,fuel,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 0x62160b51329c<2^47),if_neg (by omega),
    Nat.add_sub_cancel_left]

def sender (n : Nat) (a b c : Bool) : Fast.Clock where
  x := board n a b c
  d := site n+80
  P := 32
  E := launch 0 (tape a b c)
  B := fun j => witness (site n) (site n+80) (2^(5+j))
  H := Fast.Top.returns (k:=32) (installed n a b c)
    (by cases a <;> cases b <;> cases c <;> decide +kernel)
  L := by
    intro j
    have q := (lower (site n) 0 (fuel a b c)).changed (site n+80) (5+j)
    rw [Nat.pow_add] at q ⊢
    exact q

theorem loaded : (sender n a b c).Loaded Common.copy := by
  change (sender n a b c).table 1 (board n a b c)=[true]
  apply List.ext_getElem
  · simp [Fast.Clock.table]
  intro i hi hj
  have g : i=0 := by simp at hj;omega
  subst i
  simp only [Fast.Clock.table,List.getElem_ofFn]
  change frame (board n a b c) 31 (site n+80+1+↑(0:Nat))=true
  rw [show site n+80+1+↑(0:Nat)=site n+48+↑(33:Nat) by omega]
  exact ((installed n a b c).run 31 33).trans (by cases a <;> cases b <;> cases c <;> decide +kernel)

theorem pins :
    board n a b c (site n+62)=a ∧ board n a b c (site n+53)=b ∧ board n a b c (site n+48)=c := by
  rw [show site n+62=site n+48+↑(14:Nat) by omega,installed,
    show site n+53=site n+48+↑(5:Nat) by omega,installed]
  have e := installed n a b c 0
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [e]
  cases a <;> cases b <;> cases c <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
