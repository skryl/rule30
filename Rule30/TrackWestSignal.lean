import Rule30.TrackWestClear

namespace Rule30.TrackSignal.West
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)
open Span (clock stride picture)

/-! Every pair of ticks in the guaranteed interval is a
two-opportunity receiving window. No alignment of the pair is needed.
Echo number and command synchronization are still external. -/

variable (P : Word)

def Receive (j k t : Nat) (x : Row) :=
  PairHit (frame (row P j k x) t) (Span.ray P j)

theorem receive (j k t : Nat) (l : 2*t<j) (v : Word) :
    Receive P j k t ((clock P).row (age j v)) ↔ v.headD true=true := by
  have h := clear P j k v
  have g : Gap (row P j k ((clock P).row (age j v))) (Span.ray P j) (2+2*t) :=
    fun z a b => h z a (by omega)
  rw [Receive,window g,value]

def Signal (k t : Nat) (x : Row) :=
  ∃a, Center.Edge x (Span.edge P a) ∧ 2*t<Span.rank a ∧
      a.log2=Span.rank a+11 ∧ Receive P (Span.rank a) k t x

theorem sense (w : Word) (j k t : Nat) :
    Signal P k t (picture P w j) ↔ 2*t<j ∧ Beacon.Alarm P (picture P w j) := by
  rw [Beacon.ring,picture,Beacon.test,Span.bottom,Span.query]
  constructor
  · rintro ⟨a,h,l,g,b⟩
    have q := Span.exposed P h
    rw [q,Span.bottom] at l g b
    exact ⟨l,g,(receive P j k t l _).mp b⟩
  rintro ⟨l,g,b⟩
  refine ⟨_,Span.visible P _,?_⟩
  rw [Span.bottom]
  exact ⟨l,g,(receive P j k t l _).mpr b⟩

def Heard (x : Row) (j k t : Nat) :=
  ∃y,Beacon.Run P x j y ∧ Signal P k t y

theorem heard (w : Word) (j k t : Nat) :
    Heard P ((Span.code P).row (Weave.input w)) j k t ↔
      2*t<j ∧ Beacon.Observed P ((Span.code P).row (Weave.input w)) j := by
  rw [←Beacon.heard,Span.encoded]
  change Heard P (picture P w 0) j k t ↔ 2*t<j ∧ Beacon.Hit P (picture P w 0) j
  have g (y : Row) (l : Beacon.Run P (picture P w 0) j y) : y=picture P w j :=
    ((Span.path P w j _).mp ((Beacon.walk P w j _).mp l)).2
  constructor
  · rintro ⟨y,l,e⟩
    obtain rfl := g _ l
    obtain ⟨a,b⟩ := (sense P w j k t).mp e
    exact ⟨a,_,l,b⟩
  rintro ⟨a,y,l,b⟩
  obtain rfl := g _ l
  exact ⟨_,l,(sense P w j k t).mpr ⟨a,b⟩⟩

end Rule30.TrackSignal.West
