import Rule30.DoubleRelayBlocksInput

/-!
The low input b and incoming q meet in the remainder record.
The slot holds their XOR after 26 ticks. Altering its sign at
tick 24 changes the Y low bit of the following source pass and
preserves all later high headers.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Fixed (Bits Clear)
open Wire (Tape At site flow)
open Recurrent (toggle)

def pre (b : Bool) (bs : Bits) := stripe unit bs 1++header b++[0,0,0]
def post (bs : Bits) := stripe back bs 1++back
def rest (bs : Bits) := post bs++deck bs
def stamp (w : Nat) := 13*(span w 1+5)
def gap (w : Nat) := 13*(span w 1+5)
def ticks (w : Nat) := stamp w+26+gap w
def port (m w : Nat) := site m (span w 1+5+width w)
def flip (m w : Nat) (x : Row) := toggle (run x (stamp w+24)) (port m w+2)

variable {m : Nat} {x : Row} {b q : Bool} {bs : Bits}

theorem frontClear (b : Bool) (bs : Bits) : Clear (pre b bs) :=
  ((plain unit unitBit bs 1).join (transparent b)).join (by intro r;cases r <;> rfl)

theorem backClear (bs : Bits) : Clear (post bs) :=
  (plain back backBit bs 1).join backBit

theorem prefixLength (b : Bool) (bs : Bits) : (pre b bs).length=span bs.length 1+5 := by
  rw [pre,List.length_append,List.length_append,stripeLength _ (by rfl)];rfl

theorem suffixLength (bs : Bits) : (post bs).length=span bs.length 1+5 := by
  rw [post,List.length_append,stripeLength _ (by rfl)];rfl

theorem residue (bs : Bits) : (rest bs).length=span bs.length 1+5+width bs.length := by
  rw [rest,List.length_append,suffixLength,length]

theorem form (b : Bool) (bs : Bits) :
    deck (b::bs)=pre b bs++Fixed.digit b::0::rest bs := by
  simp only [deck,pre,rest,post,List.append_assoc]
  rfl

theorem contact (h : At m x (deck (b::bs)) q) :
    At m (run x (stamp bs.length)) (Fixed.digit b::0::rest bs) q := by
  rw [form] at h
  have a := consume h
  rwa [prefixLength,frontClear b bs q] at a

theorem middleAt (h : At m x (deck (b::bs)) q) :
    At m (run x (stamp bs.length+13)) (0::rest bs) (mix b q) := by
  have u := (contact h).next
  rw [Fixed.sign] at u;rw [run_add];exact u

theorem after (h : At m x (deck (b::bs)) q) :
    At m (run x (stamp bs.length+26)) (rest bs) (mix b q) := by
  rw [show stamp bs.length+26=stamp bs.length+13+13 by omega,run_add];exact (middleAt h).copy

theorem skipBack (h : At m x (rest bs) q) :
    At m (run x (gap bs.length)) (deck bs) q := by
  have v := consume (ds:=post bs) (rs:=deck bs) h
  rwa [suffixLength,backClear bs q] at v

theorem resume (h : At m x (deck (b::bs)) q) :
    At m (run x (ticks bs.length)) (deck bs) (mix b q) := by
  rw [ticks,run_add];exact skipBack (after h)

theorem location (m : Nat) (bs : Bits) :
    site m (0::rest bs).length-7=port m bs.length+2 := by
  rw [List.length_cons,residue]
  unfold port site Window.center;omega

theorem overwrite (h : At m x (deck (b::bs)) q) :
    let j := port m bs.length
    let t := stamp bs.length
    run x t j=b ∧ run x t (j+18)=q ∧ run x (t+24) (j+2)=mix b q ∧ run x (t+26) j=mix b q := by
  have u := contact h
  have e : site m (Fixed.digit b::0::rest bs).length=port m bs.length+18 := by
    rw [List.length_cons,List.length_cons,residue];unfold port site Window.center;omega
  have a := u.bit
  have v := u.mark
  have l := (after h).bit
  have s := (middleAt h).wrote
  rw [Wire.sign,Wire.copy,location,←run_add] at s
  rw [e] at a
  rw [Wire.high,e,Int.add_sub_cancel,
    show decide (2≤(Fixed.digit b).val)=b by cases b <;> rfl] at v
  rw [residue] at l
  exact ⟨v,a,s,l⟩

theorem aligned (x : Row) (m : Nat) (bs : Bits) :
    flip m bs.length x=Wire.changed m (0::rest bs) (run x (stamp bs.length+13)) := by
  rw [flip,Wire.changed,location,←run_add]

theorem reverse (h : At m x (deck (b::bs)) q) :
    At m (run (flip m bs.length x) 2) (rest bs) (!mix b q) := by
  rw [aligned x m bs]
  have u := (middleAt h).force
  rwa [Wire.copy] at u

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
