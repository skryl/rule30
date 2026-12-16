import Rule30.CopperGuardThreadStep

/-!
The first pass writes s+1 ordinary records and one optional
record. Both branches rewrite j+1 generated records before that
choice reaches the head. Only one branch writes the flag.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

def opt (b : Bool) := if b then ([] : Tape) else plain B

theorem shift (s j : Nat) (b : Bool) (u v : Nat) :
    current s j b (u+v)=Siren.after (current s j b u) v := Siren.add _ _ _

theorem padWrite (i m : Nat) (h : i%4=0) :
    Writes i (rep I m++zeros (4*m+1)) (buffer m) := by
  have f := seq (fill i m h) (blank _ (4*m+1))
  rw [List.append_nil] at f
  exact f

theorem packetWrite (i m : Nat) (h : i%4=0) (b : Bool) :
    Writes i (D b++rep I m++zeros (4*m+1)) (plain A++opt b++buffer m) := by
  have f := seq (variableBit i h b)
    (padWrite (i+4) m (by omega))
  rw [List.append_assoc]
  exact f

theorem firstPass (s j : Nat) (b : Bool) :
    Writes 0 (source s j b) (buffer (j+1)++opt b++buffer (s-j)) := by
  have a : (rep I j).length=4*j := by rw [copies,show I.length=4 from rfl,Nat.mul_comm]
  have f := seq (fill 0 j rfl)
    (packetWrite (0+(rep I j).length) (s-j) (by omega) b)
  have e : buffer j++plain A=buffer (j+1) := buffers j 1
  rw [source,List.append_assoc,List.append_assoc]
  simp only [List.append_assoc] at f
  rw [←e,List.append_assoc,List.append_assoc]
  exact f

theorem initial (s j : Nat) (b : Bool) :
    current s j b (4*span s j)=
      packet tag (span s j) (buffer (j+1)++opt b++buffer (s-j)) := by
  have f := firstPass s j b []
  rw [List.append_nil,Nat.zero_add,List.nil_append,(shape s j b).1] at f
  change Siren.after (Siren.start tag (source s j b)) _=_
  rw [Siren.source];exact f

theorem generated (s j : Nat) (h : j≤s) (b : Bool) :
    current s j b (4*test s)=packet tag (test s) (opt b++buffer (s+1)) := by
  obtain ⟨a,p,_⟩ := timing s j h
  rw [show 4*test s=4*span s j+16*(j+1) by omega,shift,initial,List.append_assoc,
    through _ _ p,List.append_assoc,buffers,a,show s-j+(j+1)=s+1 by omega]

theorem markerStep (s j : Nat) (h : j≤s) :
    current s j false (4*(test s+4))=
      packet tag (test s+4) (buffer (s+1)++[none]) := by
  rw [Nat.mul_add,shift,generated _ _ h]
  exact marker (test s) (timing s j h).2.2.1 _

theorem atMark (s j : Nat) (h : j≤s) :
    current s j false (4*mark s)=packet tag (mark s) (some true::buffer (s+1)) := by
  rw [mark,Nat.mul_add,shift,generated _ _ h]
  have e := blank (test s) 3 (some true::buffer (s+1))
  rw [List.append_nil] at e
  exact e

theorem arrives (s j : Nat) (h : j≤s) :
    current s j false (rank s)=packet tag (meet s) (none::buffer (s+1)) := by
  have a := (timing s j h).2.2.1
  rw [rank,meet,Nat.mul_add,show 4*(4*(s+1))=16*(s+1) by omega,shift,
    markerStep _ _ h,through _ _ (by omega)]
  rfl

theorem trainHead (s j : Nat) (h : j≤s) :
    (current s j false (rank s)).tape=train s := by
  rw [arrives s j h];rfl

end Rule30.Copper.GuardThread
