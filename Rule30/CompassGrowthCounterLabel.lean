import Rule30.CompassGrowthCounterSeed

/-!
The instruction label needs three literal bits. The active
ray indicates direction and a lower ray distinguishes the
extra INC. A bit one ray below the right edge alternates
between the DECJZ and INC labels of an ordinary transfer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter
open Ruler (frame)

theorem parity (t : Nat) :
    frame Rule30.Counter.one t (-1)=decide (t%2=1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a := Pulse.dark (x:=Rule30.Counter.one) (j:=0)
      (fun i hi => by simp [Rule30.Counter.one,show i≠0 by omega]) t
    have b : frame Rule30.Counter.one t 0=true := a.1.trans Center.single.1
    rw [Pulse.update,show (-1:Int)+1=0 by decide,b,ih]
    by_cases u : t%2=1
    · simp [u,show (t+1)%2≠1 by omega]
    simp [u,show (t+1)%2=1 by omega]

theorem even (n j : Nat) : (layout n).period j%2=0 := by
  let i := index (2*n)+4*j
  have b : 0<i := by have := (enough (2*n)).1;unfold i;omega
  have a : (layout n).period j=2^i := Nat.one_mul _
  rw [a,show i=i-1+1 by omega,Nat.pow_succ]
  simp

theorem toggle (n : Nat) (p : Slot) :
    (layout n).row p (-1)=decide ((layout n).age p%2=1) := by
  let q := layout n
  change frame Rule30.Counter.one (q.time p) (-1)=decide (q.age p%2=1)
  rw [parity,Track.time,Nat.add_mod,Track.base,Nat.mul_mod]
  have a : q.period p.index%2=0 := even n _
  simp [a]

def labelFrom (n : Nat) (z : Row) (j : Nat) : PC :=
  let q := layout n
  let mid := z (-1) ^^ decide (q.finish j%2=1)
  if q.extraBit z j then .grow
  else if z (q.ray j) then (if mid then .putY else .testX)
  else (if mid then .putX else .testY)

theorem label_read (n : Nat) {p : Slot} (h : (layout n).Valid p) :
    labelFrom n ((layout n).row p) p.index=((layout n).report p).pc := by
  let q := layout n
  have a := (layout n).watch h
  simp only [labelFrom,a.1,a.2.1,toggle]
  cases p with
  | grow _ | boot _ => rfl
  | move j o s =>
    have f := q.size j
    change q.start j≤s ∧ s≤q.finish j at h
    have m : (decide (s%2=1) ^^ decide (q.finish j%2=1))=decide ((s-q.start j)%2=1) := by
      by_cases u : s%2=1 <;> by_cases v : q.finish j%2=1 <;> simp [u,v] <;> omega
    cases o <;> simp [Track.report,Track.age,Slot.out,Slot.extra,Slot.index,m,q]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter
