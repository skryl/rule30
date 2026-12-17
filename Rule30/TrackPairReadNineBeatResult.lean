import Rule30.TrackPairReadNineBeat

/-! Universal inputs. One and the same beat works for all readers
started up to a chosen cutoff. The unknown constant can be replaced
by the time of any report that has already been observed. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Single (Begins)
open TrackFlag.Glide (firstRule)
open Pulse (Word)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2200000

def repeats (x : Nat → Bool) :=
  ∃t,Shift.hit table x t=true ∧
    ∀c,t≤c → ∃s,c<s ∧ s≤t*c ∧ ∀r,r≤c → heard x r s

def receives (x : Nat → Bool) (r : Nat) := ∃s,heard x r s

theorem fromHit {p : CTS.Program} {w : Word} (a : Begins p) {t : Nat}
    (h : Shift.hit table (sample p ((Queue.code p).row w)) t=true) :
    ∀c,t≤c → ∃s,c<s ∧ s≤t*c ∧ ∀r,r≤c → heard (sample p ((Queue.code p).row w)) r s := by
  obtain ⟨_,_,u,q⟩ := predictable a h
  intro c l
  obtain ⟨s,y,k,b⟩ := q c l
  exact ⟨s,y,Nat.le_trans k (Nat.mul_le_mul_right _ u),b⟩

theorem anyStart {p : CTS.Program} {w : Word} (a : Begins p) (r : Nat) :
    let x := sample p ((Queue.code p).row w)
    receives x r ↔ repeats x := by
  constructor
  · rintro ⟨s,h⟩
    have g := (heardTrue h).2
    exact ⟨s,g,fromHit a g⟩
  rintro ⟨t,_,y⟩
  obtain ⟨s,_,_,g⟩ := y _ (Nat.le_max_left t r)
  exact ⟨s,g _ (Nat.le_max_right t r)⟩

theorem initial (x : Nat → Bool) : receives x 0 ↔ ∃s,0<s ∧ Shift.hit table x s=true := by
  constructor
  · rintro ⟨s,g⟩
    exact ⟨s,heardTrue g⟩
  rintro ⟨s,_,g⟩
  have y : listenFrom x 0=x := by funext j;rw [listenFrom,Nat.zero_add]
  exact ⟨s,by rwa [heard,y,Nat.sub_zero]⟩

theorem fixedBeat (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    repeats (sample Fixed.source x) ↔ Two.CM.Terminates p s :=
  (anyStart (Single.begins (firstRule Fixed.P)) 0).symm.trans
    ((initial _).trans (fixedPacked p s 0))

theorem twinBeat (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    repeats (sample Twin.Fixed.program x) ↔ Two.CM.Terminates p s :=
  (anyStart (Single.begins (firstRule Twin.Fixed.P)) 0).symm.trans
    ((initial _).trans (twinPacked p s 0))

theorem fixedLate (p : Two.CM.Table) (s : Two.CM.State) (r : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    receives (sample Fixed.source x) r ↔ Two.CM.Terminates p s :=
  (anyStart (Single.begins (firstRule Fixed.P)) r).trans (fixedBeat p s)

theorem twinLate (p : Two.CM.Table) (s : Two.CM.State) (r : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    receives (sample Twin.Fixed.program x) r ↔ Two.CM.Terminates p s :=
  (anyStart (Single.begins (firstRule Twin.Fixed.P)) r).trans (twinBeat p s)

end Rule30.TrackPairRead.Nine
