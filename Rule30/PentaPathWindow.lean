import Rule30.PentaPathEmission

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

/-- Move the whole literal patch west. The displacement only uses
lengths and the table, never a simulated configuration. -/
def seed (c p : CTS.Program) (w : Word) : Row :=
  fun i => Observer.row c w (i+↑(threshold c p w))

theorem sameOffset (c p : CTS.Program) {u v : Word} (e : u.length=v.length) :
    threshold c p u=threshold c p v := by
  simp [threshold,width,TrackOrigin.tag,e]

theorem shifted (c p : CTS.Program) (w : Word) (t : Nat) (i : Int) :
    run (seed c p w) t i=run (Observer.row c w) t (i+↑(threshold c p w)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    rw [show i-1+↑(threshold c p w)=i+↑(threshold c p w)-1 by omega,
        show i+1+↑(threshold c p w)=i+↑(threshold c p w)+1 by omega]

/-- One base image and d² further exposures, fixed before the seed. -/
def logs (t : Nat) := ∃d, t=begin d+1 ∨ ∃e<d*d,t=begin d+2^e+1

def snap (d e : Nat) (b : Bool) := begin d + 2^e*b.toNat + 1

theorem record (e : i<d*d) (b : Bool) : logs (snap d i b) := by
  cases b
  · exact ⟨d,.inl (by simp [snap])⟩
  exact ⟨d,.inr ⟨i,e,by simp [snap]⟩⟩

theorem window (e : i+2≤d*d) (b : Bool) :
    begin d<snap d i b ∧ snap d i b<begin (d+1) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) e
  rw [Nat.pow_add] at h
  change 2^i*4≤begin d at h
  have := double d
  have := Nat.two_pow_pos i
  cases b <;> simp [snap,Bool.toNat] <;> omega

theorem multiple (e : i<d*d) : ∃h,begin d=2^i*(2*h) := by
  refine ⟨2^(d*d-(i+1)),?_⟩
  rw [←Nat.mul_assoc,←Nat.pow_succ,←Nat.pow_add,show i+1+(d*d-(i+1))=d*d by omega]
  rfl

def photo (c p : CTS.Program) (w : Word) (n : Nat) (b : Bool) :=
  snap (level c p w n) (exponent c w n) b

theorem inside (c p : CTS.Program) (w : Word) (n : Nat) (b : Bool) :
    logs (photo c p w n b) ∧ begin (level c p w n)<photo c p w n b ∧
    photo c p w n b < begin (level c p w n+1) := by
  have := budget c p w n
  exact ⟨record (by omega) b,window (by omega) b⟩

end Rule30.Penta.Path
