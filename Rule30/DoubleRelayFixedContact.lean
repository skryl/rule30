import Rule30.DoubleRelayFixedInput

/-!
An actual input site is rewritten in place. It holds b on contact,
the sign passes two sites east after 24 ticks, and the original site
holds b XOR q at tick 26. The following physical slots are intact.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape At site flow)
open Recurrent (toggle)

def rest (bs : Bits) := copies back (cap bs.length) (schedule bs)
def digit (b : Bool) : OutPort.Digit := if b then 2 else 0
def packet (b : Bool) (bs : Bits) := digit b::0::rest bs
def duration (w : Nat) := 65*cap w+39
def total (w : Nat) := duration w+26+65*cap w
def address (m w : Nat) := site m (5*cap w+width w)
def cut (m w : Nat) (x : Row) := toggle (run x (duration w+24)) (address m w+2)

variable {m : Nat} {x : Row} {bs : Bits} {b q : Bool}

theorem sign (b q : Bool) : OutPort.sign (digit b) q=mix b q := by
  cases b <;> cases q <;> rfl

theorem restLength (bs : Bits) : (rest bs).length=5*cap bs.length+width bs.length := by
  rw [rest,copiesLength,length];rfl

theorem elapsed (w : Nat) : 13*(width (w+1)-width w)=total w := by
  rw [width,total,duration];omega

theorem contact (h : At m x (schedule (b::bs)) q) :
    At m (run x (duration bs.length)) (packet b bs) q := by
  have a := spend (ds:=unit) rfl unitBit (n:=cap bs.length) (i:=cap bs.length)
    (rs:=tail b++rest bs) h (Nat.le_refl _)
  rw [Nat.sub_self,copies] at a
  have u : At m (run x (65*cap bs.length)) (0::0::0::packet b bs) q := a
  rw [duration,run_add,show 39=13+13+13 by omega,run_add,run_add];exact u.copy.copy.copy

theorem middle (h : At m x (schedule (b::bs)) q) :
    At m (run x (duration bs.length+13)) (0::rest bs) (mix b q) := by
  have u := (contact h).next
  rw [sign] at u;rw [run_add];exact u

theorem landed (h : At m x (schedule (b::bs)) q) :
    At m (run x (duration bs.length+26)) (rest bs) (mix b q) := by
  rw [show duration bs.length+26=duration bs.length+13+13 by omega,run_add]
  exact (middle h).copy

theorem bypass (h : At m x (rest bs) q) :
    At m (run x (65*cap bs.length)) (schedule bs) q := by
  have u := spend (ds:=back) rfl backBit (n:=cap bs.length) (rs:=schedule bs) h (Nat.le_refl _)
  rwa [Nat.sub_self,copies] at u

theorem resume (h : At m x (schedule (b::bs)) q) :
    At m (run x (total bs.length)) (schedule bs) (mix b q) := by
  rw [total,run_add];exact bypass (landed h)

theorem atAddress (m : Nat) (bs : Bits) :
    site m (0::rest bs).length-7=address m bs.length+2 := by
  rw [List.length_cons,restLength]
  unfold address site Window.center;omega

theorem sent (h : At m x (schedule (b::bs)) q) :
    run x (duration bs.length+24) (address m bs.length+2)=mix b q := by
  have r := (middle h).wrote
  rw [Wire.sign,Wire.copy,atAddress,←run_add,show duration bs.length+13+11=duration bs.length+24 by omega] at r
  exact r

theorem overwrite (h : At m x (schedule (b::bs)) q) :
    let j := address m bs.length
    let t := duration bs.length
    run x t j=b ∧ run x t (j+18)=q ∧
    run x (t+24) (j+2)=mix b q ∧ run x (t+26) j=mix b q := by
  have u := contact h
  have e : site m (packet b bs).length=address m bs.length+18 := by
    rw [packet,List.length_cons,List.length_cons,restLength]
    unfold address site Window.center;omega
  have a := u.bit
  have v := u.mark
  have l := (landed h).bit
  rw [e] at a
  unfold packet at e
  rw [Wire.high,e,Int.add_sub_cancel,show decide (2≤(digit b).val)=b by cases b <;> rfl] at v
  rw [restLength] at l
  exact ⟨v,a,sent h,l⟩

theorem aligned (x : Row) (m : Nat) (bs : Bits) :
    cut m bs.length x=Wire.changed m (0::rest bs) (run x (duration bs.length+13)) := by
  rw [cut,Wire.changed,atAddress,←run_add]

theorem reverse (h : At m x (schedule (b::bs)) q) :
    At m (run (cut m bs.length x) 2) (rest bs) (!mix b q) := by
  rw [aligned x m bs]
  have u := (middle h).force
  rwa [Wire.copy] at u

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
