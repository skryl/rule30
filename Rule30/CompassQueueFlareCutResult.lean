import Rule30.CompassQueueFlareCutDirect

/-! At length 3n+1 in the family there are n+1
potential report dates and a productive silent tape. All use
the same instrument and the same local intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
open Bell.Crest.Scan.Relay
open Pulse (Word)
open Flare.Relay (atStep target Active)

def Reports (x : Row) (t : Nat) :=
  panel.fires (run x t) ∧ ∀ j<t, ¬panel.fires (run x j)

def change (w : Word) (k : Nat) := Copy.flip (run (install.row w) (testAt k)) 10

def Miss (w : Word) (k : Nat) :=
  (atStep w (3*k+1)).tape.head?=some false ∧
  run (install.row w) (testAt k) 10=true ∧
  (∀ t≤testAt k, ¬panel.fires (run (install.row w) t)) ∧
  panel.fires (change w k) ∧ first (change w k) 16

def Hit (w : Word) (k : Nat) :=
  FirstMark w (3*k+1) ∧ (written w (3*k+1))[3*k+1-w.length]?=some true ∧
  run (install.row w) (testAt k) 10=false ∧
  Reports (install.row w) (testAt k) ∧ first (install.row w) (deadline k) ∧
  ¬panel.eventually (change w k) ∧ ¬rings (change w k)

variable {w : Word} {k : Nat}

theorem writtenBit (f : Form w) (h : Before w (3*k+1)) (l : w.length≤3*k+1) :
    (written w (3*k+1))[3*k+1-w.length]?=
      some (!run (install.row w) (testAt k) 10) := by
  have a := (readAt f h).2.2.2.2.1
  rwa [accounting f h,List.head?_drop,List.getElem?_append_right l,view,schedule] at a

theorem missed (f : Form w) (h : Before w (3*k+1))
    (m : ¬target.marked (atStep w (3*k+1))) : Miss w k := by
  obtain ⟨_,a,b,c,d,e⟩ := readAt f h
  have p := (edited f h).2 m
  have z : view w (3*k+1) 10=true := by
    rw [←Bool.not_eq_false]
    exact fun q => m (e.mp ((fires _).mpr ⟨a,b,c,q⟩))
  rw [z] at d
  rw [view,schedule] at z p
  refine ⟨d,z,?_,p⟩
  have v := (cycle (3*k+1)).1
  rw [schedule] at v
  exact fun t l => noEarlier f (h.next m) _ (by omega)

theorem hit (f : Form w) (p : FirstMark w (3*k+1)) : Hit w k := by
  have h : Before w (3*k+1) := fun i l => (p.1 _ l).2
  have e := (readAt f h).2.2.2.2.2.mpr p.2
  have g := ((fires _).mp e).2.2.2
  have v := (edited f h).1 p.2
  rw [view,schedule] at g e v
  have r := noEarlier f h
  rw [schedule] at r
  have l : w.length≤3*k+1 := by
    obtain ⟨b,z,c,rfl⟩ := f
    rcases alternatives b (z++[c]) with ⟨rfl,q⟩|⟨i,q⟩
    · exact False.elim ((endless z c q _).2 p.2)
    have u := generated b z c q
    have a := earlier (w:=tape b z c) (j:=3*(z.length+1+i)+1)
      (fun j d => (u.1 _ d).2) p
    rw [lengths];omega
  refine ⟨p,by rw [writtenBit f h l,g];rfl,g,⟨e,r⟩,?_,v⟩
  rcases paths f with ⟨a,_⟩|⟨i,d,y⟩
  · exact False.elim ((a _).2 p.2)
  have u := earlier h d
  have z := earlier (w:=w) (j:=3*i+1) (fun j t => (d.1 _ t).2) p
  rwa [show k=i by omega]

theorem choice (m i : Nat) (l : i≤m+1) :
    let w := sampleTape m i
    let k := m+1+i
    (∀ j<k, Miss w j) ∧ Hit w k := by
  have p := (firstChoice m i l).1
  have f : Form (sampleTape m i) := ⟨_,_,_,rfl⟩
  exact ⟨fun j r => missed f (fun u h => (p.1 _ (by omega)).2) (p.1 _ (by omega)).2,hit f p⟩

theorem ongoing (m : Nat) :
    let w := sampleTape m (m+2)
    (∀ j,Active (atStep w j)) ∧ ¬panel.eventually (install.row w) ∧
      ¬rings (install.row w) ∧ ∀ k,Miss w k := by
  have a := (noChoice m).1
  have f : Form (sampleTape m (m+2)) := ⟨_,_,_,rfl⟩
  refine ⟨a,?_ ,?_,fun k => missed f (fun j _ => (a j).2) (a _).2⟩
  · intro e
    obtain ⟨i,v⟩ := (allTicks f).mp e
    exact (a i).2 v
  rintro ⟨t,e⟩
  obtain ⟨i,v⟩ := (intrinsic f).mp ⟨t,(literal _).mpr e⟩
  exact (a i).2 v

theorem budget (f : Form w) :
    install.left.bits.length=143 ∧ install.right.bits.length=1 ∧
    install.start w=9 ∧ (install.data w).length=1435+3212*size w := by
  have e := Bell.Crest.Scan.Relay.budget (stretch w)
  have a : size (stretch w)=2*size w := by
    obtain ⟨b,v,c,rfl⟩ := f
    rw [stretched,scale,scale,length]
    omega
  rw [a,show 1606*(2*size w)=3212*size w by omega] at e
  rw [dataEq]
  refine ⟨e.1,e.2.1,e.2.2.1,e.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
