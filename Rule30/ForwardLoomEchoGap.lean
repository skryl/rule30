import Rule30.ForwardLoomEcho

/-!
The first double zero distinguishes any two different times on
the same row, even long after the wave has passed the observer.
-/
namespace Rule30.ForwardLoom.Echo
open Rotor.Front.Pair.Compass.Queue.Flare

variable {x : Row} {n L t u m d j : Nat} {i : Int}

/-- The distance d is measured from the receiving station to the
right cell of the observed pair. -/
theorem gap (h : Armed x (site n)) (e : first x (L+2)) (a : t<u)
    (c : u+j=L+26*m) (b : i-↑d+1=2-13*↑m) :
    ∃ k, j≤k ∧ k≤j+d+1 ∧ reading x i (t+k) ≠ reading x i (u+k) := by
  apply Classical.byContradiction
  intro f
  have y (z : Nat) (p : z≤1) :
      run x (t+j+z) (2-13*↑m)=run x (u+j+z) (2-13*↑m) := by
    have r := western (x:=x) (y:=x) (t:=t+j+z) (u:=u+j+z) (d:=d) (i:=i)
      (fun k l => by
        rw [show t+j+z+k=t+(j+z+k) by omega,show u+j+z+k=u+(j+z+k) by omega]
        exact Classical.byContradiction (fun w => f ⟨_,by omega,by omega,w⟩))
    rw [reading,reading,b] at r
    exact congrArg Prod.snd r
  have s := stations h e m
  apply s.2 (t+j) (by omega)
  have r := y 0 (by decide)
  rw [Nat.add_zero,Nat.add_zero,c] at r
  have q := y 1 (by decide)
  rw [c] at q
  exact ⟨r.trans s.1.1,q.trans s.1.2⟩

/-- Any two distinct times give different infinite histories at
every two adjacent absolute sites. -/
theorem separate (h : Armed x (site n)) (r : rings x) (i : Int) (a : t<u) :
    ∃ k, reading x i (t+k) ≠ reading x i (u+k) := by
  obtain ⟨k,w⟩ := earliest (h.detector.mp r)
  have e := h.report w
  let L := 11*k+flightTime n-2
  rw [show 11*k+flightTime n=L+2 by unfold L flightTime;omega] at e
  let m := u+(1-i).toNat
  have z : 1≤i+13*↑m := by unfold m;omega
  have v : u≤L+26*m := by unfold m;omega
  obtain ⟨j,_,_,g⟩ := gap h e a (m:=m)
    (j:=L+26*m-u) (Nat.add_sub_of_le v)
    (i:=i) (d:=(i+13*↑m-1).toNat) (by omega)
  exact ⟨j,g⟩

/-- At sites one and two the next failure of any proposed positive
period is at most half the time since the alarm plus 39 ticks away.
Here u is the newer of the two times being compared. -/
theorem bound (h : Armed x (site n)) (e : first x (L+2)) (a : t<u) (l : L≤u) :
    ∃ k, 2*k≤u-L+77 ∧ reading x 1 (t+k) ≠ reading x 1 (u+k) := by
  let m := (u-L+25)/26
  have c : u≤L+26*m ∧ L+26*m≤u+25 := by unfold m;omega
  obtain ⟨k,_,b,f⟩ := gap h e a (m:=m)
    (j:=L+26*m-u) (Nat.add_sub_of_le c.1) (i:=1) (d:=13*m) (by omega)
  exact ⟨k,by omega,f⟩

/-- The observer may first connect at any tick. -/
def interrupted (x : Row) (i : Int) (t : Nat) :=
  ∃ k,reading x i (t+k) ≠ reading x i (t+k+11)

theorem idle (h : Armed x (site n)) (r : ¬rings x) (i : Int) (a : i<site n) (t : Nat) :
    run x t i=bit (47+39*↑t+(i-site n)) := by
  have g : ∀ j≤t/11,¬release x (site n) j :=
    fun j _ e => r (h.detector.mpr ⟨j,e⟩)
  have z := ((h.hold g).prefix (t%11) (by omega)).1 _ a
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at z
  rw [z]
  exact same (by omega)

theorem periodic (h : Armed x (site n)) (r : ¬rings x) (i : Int) (a : i<site n) (t : Nat) :
    run x (t+11) i=run x t i := by
  rw [idle h r i a,idle h r i a]
  exact same (by omega)

theorem restart (h : Armed x (site n)) (a : i+1<site n) (t : Nat) :
    interrupted x i t ↔ rings x := by
  constructor
  · rintro ⟨k,e⟩
    exact Classical.byContradiction (fun r => e (Prod.ext
      (periodic h r i (by omega) _).symm (periodic h r (i+1) a _).symm))
  intro r
  obtain ⟨k,e⟩ := separate h r i (by omega : t<t+11)
  rw [show t+11+k=t+k+11 by omega] at e
  exact ⟨k,e⟩

end Rule30.ForwardLoom.Echo
