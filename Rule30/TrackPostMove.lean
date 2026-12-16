import Rule30.TrackPostIssue

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)

def Read (u : Word) (boot : Bool) (a d : Nat) (b : Bool) :=
  if boot then TrackStripe.Trigger u (a+1) ∧
      run (input u) (a+2) 0= !b ∧ d=1
  else ∃e,Ready u a e d b

def Move (u : Word) (boot : Bool) (a : Nat) (rule : Word) (t : Nat) :=
  ∃d b c, Read u boot a d b ∧
    First (Line u 0 d) (a+1) c ∧ Append u c (if b then rule else []) t

def Init (u : Word) (j : Nat) (v : Word) (boot : Bool) :=
  if boot then j=0 ∧ v=u else 0<j

variable {u v : Word} (h : u≠[]) {a j t : Nat} {b boot : Bool}

theorem Read.unique {d e : Nat} {c : Bool}
    (x : Read u boot a d b) (y : Read u boot a e c) : d=e ∧ b=c := by
  unfold Read at x y
  split at x <;> rename_i z
  · rw [if_pos z] at y
    exact ⟨x.2.2.trans y.2.2.symm,Bool.not_inj (x.2.1.symm.trans y.2.1)⟩
  rw [if_neg z] at y
  obtain ⟨_,p⟩ := x
  obtain ⟨_,q⟩ := y
  exact (p.unique q).2

include h in
theorem opened (g : Init u j (b::v) boot) :
    Read u boot (launch j (b::v)) (lag j) b := by
  unfold Read;unfold Init at g
  split <;> rename_i z
  · rw [if_pos z] at g
    obtain ⟨rfl,rfl⟩ := g
    have f := TrackStripe.lowAt (b::v)
    have x := TrackStripe.vertical f
    change TrackStripe.Trigger (b::v) (epoch (b::v)+1) ∧
      run (input (b::v)) (epoch (b::v)+2) 0= !b ∧ lag 0=1
    rw [TrackStripe.formula,lag,TrackStripe.three]
    exact ⟨f,x,rfl⟩
  rw [if_neg z] at g
  cases j with
  | zero => omega
  | succ j => exact ⟨_,issued h j b v⟩

include h in
theorem move (g : Init u j (b::v) boot) (rule : Word) :
    Move u boot (launch j (b::v)) rule t ↔
      t=launch (j+3) (v++if b then rule else []) := by
  have e := opened h g
  have l : First (Line u 0 (lag j)) (launch j (b::v)+1) (launch (j+3) v) :=
    pop h j b v
  constructor
  · rintro ⟨d,x,c,f,p,w⟩
    obtain ⟨rfl,rfl⟩ := f.unique e
    rw [p.unique l] at w;exact (write h ..).mp w
  rintro rfl
  exact ⟨_,_,_,e,l,(write h ..).mpr rfl⟩

end Rule30.TrackPost
