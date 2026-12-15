import Rule30.CompassBellCrestTempoFieldCarryAltoBack

/-! Prepare the last pair at a fixed distance after the serialized data. The same terminal works for both selectors. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)

def build (m : Menu) (j : Nat) : Nat → Row
  | 0 => Choral.cover (m j) terminal
  | d+1 => (Choral.turn (m j)).make (build m (j+1) d)

def start (m : Menu) (n : Nat) : Row := fun i =>
  if i<0 then build m 0 n i else decide (i=1)

variable {m : Menu} {j n k t : Nat} {x : Row} {s : Bool}

theorem prepared (m : Menu) (n : Nat) : LeftEq (start m n) (build m 0 n) ∧ start m n 0=false :=
  ⟨fun _ l => if_pos l,by simp [start]⟩

theorem pass (h : LeftEq x (build m j (n+1))) :
    LeftEq (run x period) (build m (j+1) n) ∧ run x period 0=Recur.result (x 0) (m j) := by
  rw [build,Choral.turnMake] at h
  have p := (Choral.emitted h).returned
  rwa [Recur.home] at p

theorem loaded (l : k≤n) : LeftEq (Recur.gate (start m n) k) (build m k (n-k)) ∧
    Recur.gate (start m n) k 0=Recur.state m false k := by
  induction k with
  | zero => exact prepared m n
  | succ k ih =>
    obtain ⟨p,a⟩ := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at p
    rw [Recur.later,Recur.state,←a]
    exact pass p


open Trill (seq)
open Coda (controls)
def row (w : Word) := start (controls w) (Coda.last w 1)

def End (r : Nat → Row) (n : Nat) (a : Bool) :=
  Entry (view (r (Recur.anchor n)) (-8722)) a ∧
    ∀t,r (Recur.anchor n+t)=run (r (Recur.anchor n)) t

theorem root (w : Word) :
    Recur.state (controls w) false (Coda.last w 1)=Chime.root (seq w) ∧
    controls w (Coda.last w 1)=false := by
  have b : Coda.last w 1=Chime.visit (seq w) 0+1 := by
    rw [Chime.visit,seq,Duet.length,Coda.last]
  have c : controls w=Chime.menu (seq w) := (Duet.menu (Duet.data w)).symm
  rw [b,c]
  exact ⟨(Chime.selectors _ _).1,(Chime.letters _ _).2.1⟩

theorem join (x : Row) : view (view x (-8697)) (-25)=view x (-8722) := by
  funext i
  rw [view,view,view];congr 1;omega

theorem endpoint (w : Word) : End (run (row w)) (Coda.last w 1) (Chime.root (seq w)) := by
  obtain ⟨a,b⟩ := loaded (m:=controls w) (Nat.le_refl (Coda.last w 1))
  rw [Nat.sub_self,build,(root w).2] at a
  have p := entrance a
  rw [b,(root w).1,Recur.out,Recur.gate,←run_add,join] at p
  exact ⟨p,fun t => run_add _ _ _⟩

variable {r : Nat → Row}

theorem End.location (h : End r n s) (t : Nat) (i : Int) :
    run (view (r (Recur.anchor n)) (-8722)) t i=r (Recur.anchor n+t) (-8722+i) := by
  rw [Fir.view_run,view,h.2]

theorem End.atSite (h : End r n s) (t : Nat) :
    Ping.atSite r (Recur.anchor n+t)=run (view (r (Recur.anchor n)) (-8722)) t 2 :=
  (h.location t 2).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
