import Rule30.CompassBellApertureSevenSoundPortRivetAbacusFinal

/-! One display schedule for every word of the same size. The first
part uses seven residues of a 512-tick moving return. The last
part follows every eighth Canal station, ending at the origin. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus

def offset (r : Nat) :=
  if r<2 then 51+8*r else if r<4 then 123+56*(r-2)
  else if r<6 then 219+24*(r-4) else 283
def readAt (k : Nat) := 512*((k-1)/7)+offset ((k-1)%7)
def writeAt (m j : Nat) := 1024*(m+j)+67
def span (m : Nat) := 8*((m+2)/4)+4
def sender (m : Nat) : Int := 533*↑(span m)
def reach (m : Nat) := 1677*span m
def first (m : Nat) := reach m+30
def hops (m j : Nat) := 16*(m-j)
def place (m j : Nat) : Int := 41*↑(hops m j)
def request (m j : Nat) := reach m-129-129*hops m j
def tailAt (m k : Nat) := first m+13*(k/7)+k%7

def time (m k : Nat) :=
  if k=0 then 0 else if k≤start m then readAt k
  else if k<release m then writeAt m (k-start m)
  else if k<finish m then request m (k-release m)
  else tailAt m (k-finish m)

variable {m k j r : Nat}

theorem offsetBits (l : r<7) :
    51≤offset r ∧ offset r≤283 ∧ offset r%8=3 ∧
      (r+1<7 → offset r<offset (r+1)) := by
  have q : ∀i : Fin 7,51≤offset i.val ∧ offset i.val≤283 ∧ offset i.val%8=3 ∧
      (i.val+1<7 → offset i.val<offset (i.val+1)) := by decide +kernel
  exact q ⟨r,l⟩

theorem readIncreasing (l : 0<k) : readAt k<readAt (k+1) := by
  unfold readAt
  obtain ⟨a,b,_,c⟩ := offsetBits (r:=(k-1)%7) (by omega)
  obtain ⟨d,_,_,_⟩ := offsetBits (r:=(k+1-1)%7) (by omega)
  by_cases g : (k-1)%7+1<7
  · specialize c g
    rw [show (k+1-1)%7=(k-1)%7+1 by omega]
    omega
  omega

theorem spanBounds (h : Good m) : 7≤m ∧ 2*m+2≤span m ∧ span m≤2*m+8 := by
  unfold span
  unfold Good at h
  omega

theorem requestForm (h : Good m) (l : j≤m) :
    request m j+129+129*hops m j=reach m ∧
    request m j%8=3 ∧ writeAt m 2<request m j := by
  have a := spanBounds h
  unfold request reach hops writeAt
  unfold span at *
  omega

theorem increasing (h : Good m) (k : Nat) : time m k<time m (k+1) := by
  obtain ⟨a,b,_,_⟩ := offsetBits (r:=(k-1)%7) (by omega)
  have d := @readIncreasing k
  have e := (requestForm h (j:=0) (by omega)).2.2
  have f := spanBounds h
  unfold time
  by_cases q : k=0
  · rw [q]
    rw [if_pos rfl,if_neg (by decide),if_pos (by unfold start;omega)];decide
  by_cases u : k<start m
  · rw [if_neg q,if_pos (by omega),if_neg (by omega),if_pos (by omega)]
    exact d (by omega)
  unfold finish release start readAt request writeAt tailAt first reach hops at *
  repeat' first | omega | split

theorem atStart (m : Nat) : time m 0=0 := rfl

theorem atRead (l : 0<k) (v : k≤start m) :
    time m k=readAt k ∧ readAt k%8=3 := by
  rw [time,if_neg (by omega),if_pos v]
  have r := (offsetBits (r:=(k-1)%7) (by omega)).2.2.1
  unfold readAt
  omega

theorem atWrite (m j : Nat) (l : 0<j) (r : j<3) :
    time m (start m+j)=writeAt m j ∧ writeAt m j%8=3 := by
  unfold time release writeAt
  repeat' first | omega | split

theorem atRequest (l : j≤m) : time m (release m+j)=request m j := by
  unfold time finish release start
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

theorem atTail (m i : Nat) : time m (finish m+i)=tailAt m i := by
  unfold time finish release start tailAt
  repeat' first | omega | split

theorem coincides (m : Nat) : time m (finish m)=first m := atTail m 0

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
