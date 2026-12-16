import Rule30.MovingReelMarchTriple

/-!
Three literal observations in each pass recover all three pending
values. The next three observations give a reversible nonlinear map
on the actual sites.
-/
namespace Rule30.MovingReel.March.Triple
open Echo (Has)
open Center.Reverse (word)
open Watched (Match)
open Watched.Control.Motion.Vault.Ray (walk hop_bit widths agrees)
open Diagonal.Packets.Ground (right)

def selected (a b c : Bool) := if a then b else c
def parity (a b c : Bool) := a ^^ b ^^ c
def triple (z : Row) := (run z 10 23, run z 10 41, run z 10 42)
def signal (a b c : Bool) := (a, parity a b c, selected a b c)
def separate (u : Bool × Bool × Bool) :=
  let (a,s,q) := u
  let other := s ^^ a ^^ q
  (a,if a then q else other,if a then other else q)

def action (u : Bool × Bool × Bool) :=
  let (a,s,q) := u
  (!a, !(q ^^ (s && a)), s ^^ a ^^ q ^^ (a && q))

variable {a b c : Bool} {z : Row}

theorem decoded (a b c : Bool) : separate (signal a b c)=(a,b,c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem nextSignal (a b c : Bool) :
    action (signal a b c)=signal (!a) b (c ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem twice (u : Bool × Bool × Bool) : action (action u)=u := by
  rcases u with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> decide +kernel

theorem onRay (z : Row) (t i : Nat) (h : i+2*t<53) :
    right z t i=(walk (word z 0 53) t).testBit i := by
  induction t generalizing i with
  | zero => rw [right,run,walk,Center.word_bit _ _ (show i<53 by omega)];simp
  | succ t ih =>
    rw [Diagonal.Packets.Ground.step,show (i:Int)+1=↑(i+1:Nat) by omega,
      show (i:Int)+2=↑(i+2:Nat) by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      walk,hop_bit]

set_option maxHeartbeats 1800000

theorem observe (e : Has z (record a b c)) : triple z=signal a b c := by
  have m : Match (word z 0 53) (code a b c) 50 := by
    intro i l
    rw [←show word z 0 50=code a b c from e,Center.word_bit _ _ (by omega),
      Center.word_bit _ _ (by omega)]
  have k : 33≤widths 50 (code a b c) 10 := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  have f (i : Nat) (l : i<33) : run z 10 (i+10)=(walk (code a b c) 10).testBit i :=
    (onRay z 10 i (by omega)).trans (agrees m 10 i (by omega))
  change (run z 10 (↑(13:Nat)+10),run z 10 (↑(31:Nat)+10),run z 10 (↑(32:Nat)+10))=signal a b c
  rw [f _ (by decide),f _ (by decide),f _ (by decide)]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem controls (e : Has z (record a b c)) :
    run z 10 42=(if run z 10 23 then b else c) := by
  have u := observe e
  rw [←show (triple z).1=run z 10 23 from rfl,
    ←show (triple z).2.2=run z 10 42 from rfl,u]
  rfl

end Rule30.MovingReel.March.Triple
