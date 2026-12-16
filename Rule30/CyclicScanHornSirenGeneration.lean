import Rule30.CyclicScanHornSirenSimulation

/-! Literal four-bit feedback. The initial generated one returns after the waiting prefix. Both highs of every flag are live writes. Each resulting packet comes back to the physical head and is issued twice again. -/
namespace Rule30.CyclicScan.HornSiren
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren (packet train render more expand letter)
open Pulse (Word)
set_option Elab.async false

def bitAt (x : Row) (k : Nat) := !run x (readTime k) 7
def four (x : Row) (k : Nat) : Word := [bitAt x k,bitAt x (k+1),bitAt x (k+2),bitAt x (k+3)]

def printed (x : Row) (k : Nat) :=
  payload (run x (writeTime k))=flag ∧ pins (run x (writeTime k))=flag ∧
  detector.fires (run x (dateAt k)) ∧ found x (dateAt k)

def Reissued (x : Row) (j : Nat) :=
  four x (4*j)=flag ∧ printed x (4*j+1) ∧ printed x (4*j+2)

variable {x : Row} {p k j : Nat} {b : Bool}

theorem Ready.four (g : Ready x (key p) b) {a c d e : Bool} {v : Word}
    (h : (orbit p b k).tape=a::c::d::e::v) :
    HornSiren.four x k=[a,c,d,e] := by
  obtain ⟨u,u0,u1,_⟩ := g.pop k
  obtain ⟨w,w0,w1,_⟩ := g.pop (k+1)
  obtain ⟨r,r0,r1,_⟩ := g.pop (k+2)
  obtain ⟨z,z0,_⟩ := g.pop (k+3)
  obtain ⟨a0,rfl⟩ := List.cons.inj (u0.symm.trans h)
  obtain ⟨b0,rfl⟩ := List.cons.inj (w0.symm.trans u1)
  obtain ⟨c0,rfl⟩ := List.cons.inj (r0.symm.trans w1)
  have d0 := (List.cons.inj (z0.symm.trans r1)).1
  unfold HornSiren.four bitAt
  rw [a0,b0,c0,d0]

theorem Ready.print (g : Ready x (key p) true) (h : key p k=badge) : printed x k := by
  have e := (flagged _ _).mpr (show key p k=badge ∧ true=true from ⟨h,rfl⟩)
  have a : Signal (key p) true (dateAt k) := ⟨k,rfl,e⟩
  exact ⟨(g.writes k).1.trans e,(g.writes k).2.2.1.mpr e,
    (g.alarm _).2.mpr a,(g.alarm _).1.mpr a⟩

theorem Ready.reissued (g : Ready x (key p) true)
    (l : j=date p+3 ∨ date p+5≤j) : Reissued x j := by
  have e : doubledAt p j=true := decide_eq_true l
  have f : ∃u,orbit p true (4*j)=packet original j (none::u) := by
    obtain ⟨a,u,t,h⟩ := follows p true j
    rw [h.1,e] at t
    exact ⟨u,t⟩
  obtain ⟨u,h⟩ := f
  refine ⟨g.four (v:=render u) (by rw [h];rfl),g.print ?_,g.print ?_⟩
  · rw [key,show (4*j+1)/4=j by omega,show (4*j+1)%4=1 by omega,task,e]
    rfl
  rw [key,show (4*j+2)/4=j by omega,show (4*j+2)%4=2 by omega,task,e]
  rfl

theorem Ready.begin (g : Ready x (key p) true) :
    payload (run x (writeTime 0))=[true,false,false,false] ∧
    payload (run x (writeTime 4))=[false,false,false,false,true,false,false,false] ∧
    HornSiren.four x (firstPop p)=payload (run x (writeTime 0)) ∧ printed x (firstPop p) ∧
    Reissued x (date p+3) ∧ Reissued x (date p+5) ∧ Reissued x (date p+6) := by
  rw [(g.writes 0).1,(g.writes 4).1]
  refine ⟨rfl,rfl,g.four (v:=render [lo,hi]) ?_,g.print (earliestKey p),
    g.reissued (Or.inl rfl),g.reissued (by omega),g.reissued (by omega)⟩
  rw [firstPop,arrival];rfl

/-- The two freshly written packets queue behind precisely k+2 older flags.
After those pass, both are at the front in order. -/
theorem front (p k : Nat) :
    let j := date p+(k+5)
    orbit p true (4*(j+1))=packet original (j+1) (train (k+2)++[none,none]) ∧
    orbit p true (4*(j+(k+3)))=
      packet original (j+(k+3)) ([none,none]++train (2*(k+2))) := by
  let j := date p+(k+5)
  have a := trainAt p k
  change orbit p true (4*j)=packet original j (train (k+3)) at a
  have u : orbit p true (4*(j+1))=packet original (j+1) (train (k+2)++[none,none]) := by
    rw [Nat.mul_succ,orbit,Siren.add,←orbit,a,more (k+2),Siren.cycle,Siren.write]
  refine ⟨u,?_⟩
  change orbit p true (4*(j+(k+3)))=packet original (j+(k+3)) _
  rw [show 4*(j+(k+3))=4*(j+1)+4*(k+2) by omega,
    orbit,Siren.add,←orbit,u,expand,show j+1+(k+2)=j+(k+3) by omega]

theorem Ready.generations (g : Ready x (key p) true) (k : Nat) :
    let j := date p+(k+5)
    Reissued x j ∧ Reissued x (j+(k+3)) ∧ Reissued x (j+(k+3)+1) :=
  ⟨g.reissued (by omega),g.reissued (by omega),g.reissued (by omega)⟩

end Rule30.CyclicScan.HornSiren
