import Rule30.TrackSpoolQuotientDelayTrailPlan

/-!
Read a mixed suffix in order. Each bit is present before its first
transition, whose exact time depends only on lower charges. Later
bits, and the age paid to reach the observation row, cannot affect it.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Format
variable (f : Format)

def date (i m : Nat) := (f.tap i-f.panel.edge m+1)/2

theorem delayed (i m : Nat) (h : m<f.cap i) : f.hold<f.date i m := by
  have := (f.clearance i m h).1
  unfold date
  omega

theorem stride (i m : Nat) (h : m<f.cap i) (b : Bool) :
    f.date i m+f.hold<f.date (i+1) (m+f.charge i b) := by
  have a := (f.clearance i m h).1
  have c : f.charge i b≤f.weight i := by unfold charge;split <;> omega
  have := f.distance i
  unfold date
  unfold Panel.edge at *
  omega

theorem advance (i m : Nat) (h : m<f.cap i) :
    f.date (i+1) (m+f.charge i true)+68*f.weight i=f.date (i+1) m := by
  have a := (f.clearance _ _ (f.shift i m h true)).1
  unfold date
  unfold Panel.edge charge at *
  simp only [if_true] at *
  omega

theorem head (i m : Nat) (h : m<f.cap i) (b : Bool) (w : Word) :
    f.panel.raw (m+f.pack i (b::w)) (f.tap i)=b := by
  obtain ⟨z,y⟩ : 2^(f.level i+1) ∣ f.pack (i+1) w :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (f.rises i)) (f.multiple (i+1) w)
  have r := (f.clearance i m h).1
  have t := (f.panel.last m).2 (f.tap i) (by omega)
  rw [pack,y,←Nat.add_assoc,f.panel.higher _ (f.level i) _ (f.tap i) (Nat.le_refl _)]
  cases b with
  | false => simpa [charge] using t
  | true =>
    have q : f.panel.raw (m+f.weight i) (f.tap i)=(!f.panel.raw m (f.tap i)) :=
      f.panel.dial.flip f.panel.lawful m (f.level i)
    rw [t] at q
    exact q

def Fits (x : Row) (i m : Nat) (w : Word) :=
  ∀k<f.tap (i+w.length),Time.west x 0 k=f.panel.raw (m+f.pack i w) k

def Track (x : Row) (i m : Nat) : Word → Prop
  | [] => True
  | b::w => x (f.ray i)=b ∧ Gap x (f.ray i) (f.tap i-f.panel.edge m) ∧
    Track x (i+1) (m+f.charge i b) w

theorem serial {x : Row} (i m : Nat) (w : Word) (h : m<f.cap i) (eq : f.Fits x i m w) :
    f.Track x i m w := by
  induction w generalizing i m with
  | nil => trivial
  | cons b w ih =>
    have c := (f.clearance i m h).1
    have l : f.tap i<f.tap (i+(b::w).length) :=
      f.panel.dial.increasing (f.ordered (by simp))
    have earlier (k : Nat) (r : k<f.tap i) : x (0-1-↑k)=f.panel.raw m k := by
      obtain ⟨z,y⟩ := f.multiple i (b::w)
      have t := eq k (by omega)
      rw [y,weight,f.panel.lower _ _ _ _ r] at t
      exact t
    rw [Track]
    refine ⟨(eq _ l).trans (f.head _ _ h b w),⟨by omega,?_,?_⟩,
      ih _ _ (f.shift i m h b) ?_⟩
    · rw [ray,show (0:Int)-1-↑(f.tap i)+↑(f.tap i-f.panel.edge m:Nat)=
          0-1-↑(f.panel.edge m) by omega,earlier _ (by omega)]
      exact (f.panel.last m).1
    · intro k p q
      rw [ray,show (0:Int)-1-↑(f.tap i)+↑k=0-1-↑(f.tap i-k:Nat) by omega,earlier _ (by omega)]
      exact (f.panel.last m).2 _ (by omega)
    intro k p
    rw [Nat.add_assoc,←pack]
    exact eq k (by rw [List.length_cons,show i+(w.length+1)=i+1+w.length by omega];exact p)

end Format
end Rule30.TrackSpool.Quotient.Delay.Trail
