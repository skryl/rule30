import Rule30.CompassBellCrestTempoFieldCarryAltoOnset

/-! Four fixed Ping tests cover every positive turn of a Duet packet, including consecutive positives. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def pulseAt (r : Nat → Row) (t : Nat) := ∃d,1≤d ∧ d≤4 ∧ Ping.test r d t
def hit (r : Nat → Row) (t : Nat) := pulseAt r t ∧ liveAt r t
def report (r : Nat → Row) (u : Nat) := (91≤u ∧ hit r (u-91)) ∨ high r u
def occurs (x : Row) := ∃u,report (run x) u

variable {m : Menu} {j k n t : Nat} {x : Row}

theorem priorZero (b : m j=false) (l : j<k) (q : Recur.state m false k=true) :
    ∃i,j≤i ∧ i<k ∧ m i=false ∧ Recur.state m false i=false := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Recur.state] at q
    cases e : m k
    · refine ⟨k,by omega,by omega,e,?_⟩
      cases c : Recur.state m false k <;> simp [c,e,Recur.result] at q ⊢
    have v : j<k := by
      by_cases p : j=k
      · rw [←p,b] at e;contradiction
      omega
    obtain ⟨i,a,c,d,f⟩ := ih v (by simpa [e,Recur.result] using q)
    exact ⟨_,a,by omega,d,f⟩

theorem preceding (p : Duet.packet m) (g : Echo.joint m k) :
    ∃d,1≤d ∧ d≤4 ∧ d+1≤k ∧ m (k-d)=false ∧ Recur.state m false (k-d)=false := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp g
  have h : 3≤k := by
    by_cases l : 3≤k
    · exact l
    rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
    · contradiction
    · exact False.elim (Bool.noConfusion (b.symm.trans (p 0).2.1))
    exact False.elim (Bool.noConfusion (b.symm.trans (p 0).2.2.1))
  let j := (k-3)/6
  have r : 6*j+2<k ∧ k≤6*j+8 := by unfold j;omega
  have v : k≤6*j+6 := by
    by_cases l : k≤6*j+6
    · exact l
    rcases show k=6*(j+1)+1 ∨ k=6*(j+1)+2 by omega with e|e
    · rw [e,(p _).2.1] at b;contradiction
    rw [e,(p _).2.2.1] at b;contradiction
  obtain ⟨i,d,c,e,f⟩ := priorZero (p j).2.2.1 r.1 a
  refine ⟨k-i,by omega,by omega,by omega,?_⟩
  rw [show k-(k-i)=i by omega]
  exact ⟨e,f⟩

theorem packet (h : Choral.Loaded m 0 x) (a : x 0=false) (p : Duet.packet m) (t : Nat) :
    pulseAt (run x) t ↔ ∃k,t=pulse k ∧ Echo.joint m k := by
  constructor
  · rintro ⟨d,_,_,g⟩
    obtain ⟨k,_,e,b,_⟩ := Ping.sound h a g
    exact ⟨k,e,b⟩
  rintro ⟨k,rfl,g⟩
  obtain ⟨d,i,j,l,b,c⟩ := preceding p g
  exact ⟨d,i,j,(Ping.read h a l).mpr ⟨g,b,c⟩⟩

theorem hits (w : Word) (t : Nat) :
    hit (system w) t ↔ ∃k,k<Coda.last w 1 ∧ t=pulse k ∧ Coda.visit w k := by
  have b : pulseAt (run (Choral.initial (Coda.controls w) false)) t ↔
      ∃k,t=pulse k ∧ Coda.visit w k := by
    obtain ⟨h,a⟩ := Choral.activated (Coda.controls w) false
    rw [packet h a (Duet.formed _ _)]
    simp only [Coda.visit,Duet.entry,Chime.atOne,Chime.current,Duet.menu,Echo.joint,Coda.controls]
  constructor
  · rintro ⟨⟨d,i,j,q⟩,g⟩
    have l := (regular w).2.only g
    rw [system,launch,row,transfer _ l] at q
    obtain ⟨k,rfl,a⟩ := b.mp ⟨_,i,j,q⟩
    exact ⟨k,by unfold pulse Recur.anchor period at l;omega,rfl,a⟩
  rintro ⟨k,l,rfl,a⟩
  obtain ⟨d,i,j,q⟩ := b.mpr ⟨_,rfl,a⟩
  rw [system,launch,row]
  refine ⟨⟨d,i,j,(transfer _ (by unfold pulse Recur.anchor period;omega)).mpr q⟩,?_⟩
  rw [liveAt,column _ (by unfold pulse Recur.anchor period;omega),
    column _ (by unfold pulse Recur.anchor period;omega)]
  exact openAt _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
