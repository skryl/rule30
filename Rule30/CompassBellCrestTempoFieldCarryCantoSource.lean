import Rule30.CompassBellCrestTempoFieldCarryCantoReport

/-! The time of the edited generated pair can be arbitrarily late on one fixed installation. Its own readings survive. Every subsequent selector and wait flips. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


open Trill (seq startTurn)
open Alto (system)

variable {r : Nat → Row} {n t u k i : Nat} {s : Bool} {w : Word}

theorem before (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : i≤3*k+1) :
    Read (cut r (day n k) e) (Alto.stamp n i)
      (Trill.first false (i%3)) (Trill.second (i%3)) := by
  have p := natural h i
  refine ⟨((recover h k e).shot _).mpr ⟨_,rfl⟩,?_⟩
  by_cases g : i=3*k+1
  · rw [g,show (3*k+1)%3=1 by omega]
    exact unchanged h k e (!e)
  have a : Alto.stamp n i+3≤day n k := by rw [date];unfold Alto.stamp;omega
  have b := Carry.date (Trill.first false (i%3))
  rw [Ping.atSite,cut,earlier _ _ _ (by omega),earlier _ _ _ (by omega)]
  exact p.2

theorem paired (w : Word) (j : Nat) :
    Read (system w) (Alto.date w j) (Chime.current (seq w) (startTurn w+j))
      (Chime.menu (seq w) (startTurn w+j)) := by
  have l : j%3<3 := by omega
  rw [show startTurn w+j=startTurn w+3*(j/3)+j%3 by omega,
    Trill.menu _ _ l,Trill.values _ _ l,Trill.polarity]
  exact natural (Alto.regular w) j

theorem generated (w : Word) (j : Nat) :
    let x := system w
    let t := Alto.date w j
    let k := startTurn w+j
    let i := Chime.date (seq w) k
    let u := Chime.go (Duet.entry w) i
    let v := Chime.go (Duet.entry w) (i+1)
    let a := Ping.atSite x t
    let row := x (t+delay a)
    shot x t ∧ u.tape.head?=some a ∧ v.tape.head?=some (row (operand a)) ∧
      v.phase.val=u.phase.val+1 ∧ (Chime.target.marked v ↔ row (-8728)=true) := by
  obtain ⟨a,b,c,d⟩ := Chime.consecutive (seq w) (startTurn w+j)
  obtain ⟨g,r,p,q⟩ := paired w j
  dsimp only
  rw [r,p,q]
  exact ⟨g,b,d,by rw [Duet.entry];exact c.trans (congrArg (·+1) a.symm),Chime.atOne _ _⟩

def edited (w : Word) (k : Nat) (e : Bool) :=
  cut (system w) (day (Coda.last w 1) k) e

theorem loaded (p : Chime.root (seq w)=true) :
    Alto.Covered (system w) (Coda.last w 1) true := by
  rw [←p];exact Alto.regular w

theorem all (p : Chime.root (seq w)=true) (k : Nat) (e : Bool) (j : Nat) :
    let a := Chime.current (seq w) (startTurn w+j)
    let b := Chime.menu (seq w) (startTurn w+j)
    Read (edited w k e) (Alto.date w j) (if 3*k+1<j then !a else a) b := by
  dsimp only
  have l : j%3<3 := by omega
  rw [show startTurn w+j=startTurn w+3*(j/3)+j%3 by omega,
    Trill.menu _ _ l,Trill.values _ _ l,Trill.polarity,p]
  split
  · rename_i g
    rw [show (!(Trill.first (!true) (j%3)))=Trill.first true (j%3) by
      unfold Trill.first;split <;> rfl]
    exact changed (loaded p) k e g
  exact before (loaded p) k e (by omega)

theorem exact (w : Word) (t : Nat) :
    report (system w) t ↔ ∃k,t=Alto.finish w k ∧ Coda.visit w k :=
  (normalReport (Alto.regular w) t).trans (Alto.exact w t)

theorem post (p : Chime.root (seq w)=true) (k : Nat) (e : Bool) (t : Nat) :
    report (edited w k e) t ↔ t≤day (Coda.last w 1) k+1 ∧
      ∃i,t=Alto.finish w i ∧ Coda.visit w i := by
  rw [edited,reports (loaded p),exact]

theorem onset (p : Chime.root (seq w)=true) (k : Nat) (e : Bool) (t : Nat) :
    broken (edited w k e) t ↔ t=day (Coda.last w 1) k+lag e :=
  exactly (loaded p) _ _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
