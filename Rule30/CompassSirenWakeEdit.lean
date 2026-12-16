import Rule30.CompassSirenWakeClock

/-!
The pair measurement is causal. A single changed bit on a live
launch of 11 suffices to suppress the passing front and to switch
the complete third-record detector. No validity assumption is made
on the edited queue. No cell below the chosen bit is replaced.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren.Wake

open Ruler (frame)
open Queue (panel body)
open Pulse (Word)

variable {x y : Row} {d e P : Nat}

theorem prefixRead (h : ∀ i≥ -2-(d:Int), x i=y i) (t k : Nat) (l : k≤d) :
    pulse (frame x t) k=pulse (frame y t) k := by
  rw [pulse,pulse,←Ruler.add,←Ruler.add]
  exact Ruler.same h _ _ (by omega)

theorem transfer (h : ∀ i≥ -2-(d:Int), x i=y i) {u a : Nat}
    (c : Cut (frame x u) e) (l : e≤d) (r : Record P (frame x u) a) :
    Record P (frame y u) a := by
  have f : Cut (frame y u) e := by
    refine ⟨by rw [←prefixRead h u e l];exact c.1,?_⟩
    intro k g
    rw [←prefixRead h u k (by omega)]
    exact c.2 k g
  have s (k : Nat) :
      Longer (frame x u) (frame (frame x u) (P*k)) ↔
      Longer (frame y u) (frame (frame y u) (P*k)) := by
    rw [←Ruler.add,←Ruler.add]
    constructor
    · rintro ⟨j,t,b⟩
      cases c.unique t
      exact ⟨_,f,fun i z => by rw [←prefixRead h _ _ (by omega)];exact b i z⟩
    rintro ⟨j,t,b⟩
    cases f.unique t
    exact ⟨_,c,fun i z => by rw [prefixRead h _ _ (by omega)];exact b i z⟩
  exact ⟨r.1,(s a).mp r.2.1,fun k lo hi g => r.2.2 k lo hi ((s k).mpr g)⟩

variable (p : CTS.Program) (j : Nat) (w : Word)

private theorem slot (v : Word) (a r : Nat)
    (h : ∃ k, body v+1+a=2^r*(2*k+1)) :
    let q := panel p
    let z := frame (Queue.install p j v) (q.P*(2^j*a))
    Cut z (q.distance (j+r)) ∧ Record q.P z (2^j*2^r) := by
  refine ⟨streak (p:=p) ?_,leg p j v a r h⟩
  obtain ⟨k,g⟩ := h
  change (panel p).touch ((panel p).after ((panel p).stream (Queue.launch j v)) _) _
  rw [(panel p).clock,Queue.formula,←Nat.mul_add,g,←Nat.mul_assoc,←Nat.pow_add]
  exact (panel p).tagged ..

private theorem before (b : Bool) :
    ∃ k, body (true::b::w)+1+1=2^3*(2*k+1) := by
  refine ⟨body (b::w)/2,?_⟩
  rw [Queue.twice,body]
  simp [Bool.toNat];omega

private theorem low :
    ∃ k, body (true::false::w)+1+9=2^4*(2*k+1) :=
  ⟨1+2*body w,by simp [body,Bool.toNat];omega⟩

private theorem high :
    ∃ k, body (true::true::w)+1+9=2^6*(2*k+1) := by
  refine ⟨body w/2,?_⟩
  rw [Queue.twice]
  simp [body,Bool.toNat];omega

private theorem deeper {k l : Nat} (h : k<l) :
    (panel p).distance k<(panel p).distance l := by
  have := (panel p).decreasing h
  have a := (panel p).geometry k
  have b := (panel p).geometry l
  omega

/-- At the strobe after both putative one-pops, a passing front
at this one crossing reads the actual second bit. -/
theorem crossing (b : Bool) :
    let q := panel p
    pulse (frame (Queue.install p j (true::b::w)) (q.P*(2^j*9))) (q.distance (j+4))=b := by
  cases b
  · exact (slot p j _ 9 4 (low w)).1.1
  exact (slot p j _ 9 6 (high w)).1.2 _ (deeper p (by omega))

theorem bounded (h : ∀ i≥(panel p).tap (j+4),
    Queue.install p j (true::false::w) i=y i) :
    Third (panel p).P y (2^j*25) := by
  let v := true::false::w
  have a := slot p j v 0 0 ⟨body v/2,by rw [Queue.twice];simp⟩
  have b := slot p j v 1 3 (before w false)
  have c := slot p j v 9 4 (low w)
  have z : -2-(↑((panel p).distance (j+4)):Int)=(panel p).tap (j+4) :=
    ((panel p).geometry _).2.1
  rw [←z] at h
  have i := transfer h a.1 (Nat.le_of_lt (deeper p (by omega))) a.2
  have r := transfer h b.1 (Nat.le_of_lt (deeper p (by omega))) b.2
  have s := transfer h c.1 (Nat.le_refl _) c.2
  simp only [Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Ruler.origin] at i r
  rw [show 2^j*9=2^j+2^j*2^3 by omega] at s
  exact ⟨_,_,_,i,r,s,by omega⟩

theorem agree : ∀ i≥(panel p).tap (j+4),
    Queue.install p j (true::false::w) i=
      edit (Queue.install p j (true::true::w)) ((panel p).distance (j+4)) i := by
  have e : Queue.launch j (true::true::w)=Queue.launch j (true::false::w)+2^(j+4)*1 := by
    rw [Queue.formula,Queue.formula,Nat.pow_add,Nat.mul_one,←Nat.mul_add]
    congr 1
    simp [body,Bool.toNat];omega
  have z : -2-(↑((panel p).distance (j+4)):Int)=(panel p).tap (j+4) :=
    ((panel p).geometry _).2.1
  intro i hi
  rw [Queue.install,edit,z,Queue.install,Queue.Panel.deck,Queue.Panel.deck,e]
  split
  · next g => rw [g,(panel p).stride];simp
  · next g => exact ((panel p).periodic _ _ _ _ (by omega)).symm

theorem suppress :
    let q := panel p
    let u := Queue.install p j (true::true::w)
    let v := edit u (q.distance (j+4))
    let t := q.P*(2^j*9)
    pulse (frame u t) (q.distance (j+4))=true ∧
    pulse (frame v t) (q.distance (j+4))=false ∧
    Third q.P u (2^j*73) ∧ Third q.P v (2^j*25) ∧
    Send q.P u ∧ ¬Send q.P v := by
  have a := agree p j w
  have b := bounded p j w a
  have z : -2-(↑((panel p).distance (j+4)):Int)=(panel p).tap (j+4) :=
    ((panel p).geometry _).2.1
  rw [←z] at a
  refine ⟨crossing p j w true,(prefixRead a _ _ (Nat.le_refl _)).symm.trans
    (crossing p j w false),clock p j _,b,(signal p j _).mpr ⟨_,rfl⟩,?_⟩
  rintro ⟨d,h,g⟩
  rw [h.unique b] at g
  have f : Send (panel p).P (Queue.install p j (true::false::w)) :=
    ⟨_,clock p j _,g⟩
  simpa using (signal p j _).mp f

end Rule30.Rotor.Front.Pair.Compass.Siren.Wake
