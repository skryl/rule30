import Rule30.DoubleRelayFreshPairRun

/-!
The first-pin records at the writes, old reads, and admissions
agree with one pair of FIFO digits updated by the actual tests.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
open Serial (writeTime seenTime returnTime)
set_option Elab.async false

def view (s : Supply) (z : Bits) (a : Schedule) (n : Nat) :=
  pins (trace s z a (writeTime n))

variable (s : Supply) (z : Bits) (a : Schedule) (k : Nat)

theorem read {n : Nat} {y : Bits} (e : answer s z a n=pack y) :
    view s z a n=y := by
  have h := written s z a n
  rw [e] at h
  exact twoPins h

theorem young :
    let y := state s z a k
    let x := pair s z a k 0
    x=combine y (a k 0) ∧
      view s z a (index s k 2)=(x.1,y.2) ∧
      view s z a (index s k 5)=(x.2,x.1) := by
  obtain ⟨u,v,w⟩ := youngPair (a k) s.later.length (state s z a k)
  dsimp only [pair]
  rw [w]
  refine ⟨rfl,read _ _ _ ?_,read _ _ _ ?_⟩
  · rw [timed _ _ _ _ _ (by unfold turns;omega),slot,u];rfl
  rw [timed _ _ _ _ _ (by unfold turns;omega),slot,v];rfl

theorem heldAt (p : Nat) (l : p≤s.later.length) :
    view s z a (held s k p)=pair s z a k p := by
  apply read
  by_cases e : p<s.later.length
  · rw [held,timed _ _ _ _ _ (by unfold turns;omega),slot]
    exact crossAt _ _ p 0 (by rwa [old_length]) (by decide)
  rw [held,timed _ _ _ _ _ (by unfold turns;omega),slot]
  have v := ready (old s k) (save (a k) s.later.length (state s z a k) (4*p+6))
  rw [show (old s k).length=p by rw [old_length];omega] at v
  exact v

theorem crossing (j : Nat) (l : j<s.later.length) :
    let y := pair s z a k j
    let v := a k (j+1)
    let x := view s z a
    let n := cross s k j
    let d := bit (old s k) j
    pair s z a k (j+1)=combine y v ∧
      x (n 0)=y ∧ x (n 1)=invert d y ∧ x (n 2)=y ∧
      x (n 3)=(y.2 ^^ v.2,y.1) ∧
      ((x (n 0)).1 ^^ (x (n 1)).1)=d := by
  obtain ⟨u,v,w,g⟩ := spanPair (a k) s.later.length (state s z a k) j l
  have t : j<(old s k).length := by rwa [old_length]
  have e : view s z a (cross s k j 0)=pair s z a k j := heldAt _ _ _ _ _ (by omega)
  have f : view s z a (cross s k j 1)=invert (bit (old s k) j) (pair s z a k j) := by
    apply read
    rw [cross,timed _ _ _ _ _ (by unfold turns;omega),slot,u,crossAt _ _ _ _ t (by decide)]
    rfl
  dsimp only
  refine ⟨g,e,f,read _ _ _ ?_,read _ _ _ ?_,?_⟩
  · rw [cross,timed _ _ _ _ _ (by unfold turns;omega),slot,v,crossAt _ _ _ _ t (by decide)]
    rfl
  · rw [cross,timed _ _ _ _ _ (by unfold turns;omega),slot,w,crossAt _ _ _ _ t (by decide)]
    rfl
  rw [e,f]
  simp [invert]

theorem fifo (p : Nat) (l : p≤s.later.length) :
    let v := view s z a (held s k p)
    queue (old s k) s.later (pair s z a k p) (p+4)=
      (old s k).drop p++[true,v.1,v.2] := by
  rw [heldAt _ _ _ _ _ l]
  exact delayed _ _ _ _ l

theorem resumed (i : Nat) (l : i<9) :
    answer s z a (reuse s k i)=Admission.code [] (out s z a k) i := by
  rw [reuse,timed _ _ _ _ _ (by unfold turns resume;omega),slot,
    stable _ _ _ _ (by unfold resume;omega),←begin s k,arrival]
  rfl

theorem controls :
    let x := view s z a
    let y := out s z a k
    x (reuse s k 0)=y ∧ x (reuse s k 1)=swap y ∧
    queue (old s k) s.later y (s.later.length+5)=[y.1,y.2,true] ∧
    queue (old s k) s.later y (s.later.length+8)=payload y ∧
    state s z a (k+1)=Admission.next y := by
  exact ⟨read _ _ _ (resumed _ _ _ _ 0 (by decide)),read _ _ _ (resumed _ _ _ _ 1 (by decide)),
    (entrance _ _ _ 0 (by decide)).1,(transfer _ _ _ 0).1.trans (bodyStart _ _),rfl⟩

theorem atMarker (i : Nat) (l : i<6) :
    answer s z a (marker s k i)=emit i (out s z a k) := by
  rw [marker,Nat.add_assoc]
  exact (resumed s z a k (3+i) (by omega)).trans (emitAt [] _ i l)

theorem occurrence (n : Nat) :
    answer s z a n=0 ↔ ∃ r i,i<6 ∧ n=marker s r i ∧ out s z a r=target i := by
  constructor
  · let k := n/turns s.later
    let p := n%turns s.later
    have l : p<turns s.later := Nat.mod_lt _ (positive _)
    have v : p<turns (old s k) := by rwa [count]
    intro h
    obtain ⟨i,u,e,a'⟩ := (isZero (old s k) (save (a k) s.later.length (state s z a k) p)
      p v).mp h
    rw [begin] at e
    rw [stable _ _ _ _ (by unfold resume at e;omega)] at a'
    exact ⟨k,i,u,by unfold marker index;rw [←e];exact (Nat.div_add_mod n _).symm,a'⟩
  rintro ⟨r,i,l,rfl,e⟩
  rw [atMarker _ _ _ _ _ l,pulse];exact e

theorem detect (t : Nat) :
    signal.fires (trace s z a t) ↔
      ∃ r i,i<6 ∧ t=seenTime (marker s r i) ∧ out s z a r=target i := by
  rw [signal,events]
  constructor
  · rintro ⟨n,g,h⟩
    obtain ⟨r,i,l,rfl,e⟩ := (occurrence _ _ _ _).mp h
    exact ⟨r,i,l,g,e⟩
  rintro ⟨r,i,l,e,h⟩
  exact ⟨_,e,(occurrence _ _ _ _).mpr ⟨r,i,l,rfl,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
