import Rule30.TrackSpoolSpindlePortalContactProgram

/-!
An ordinary orbit with two independently writable input locations.
The branch reads a prior physical write at an arbitrarily high rank.
The last update occurs in a single cell at one fixed date for all
four assignments to the two input locations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open HeadContact (Reaches probe)

def date (i m : Nat) := endAt i m+(rank i/2+2)
def output (i m : Nat) (a b : Bool) :=
  Rule30.run (input i m a b) (date i m) (target i+↑(date i m))
def prior (i m : Nat) (a b : Bool) :=
  Rule30.run (input i m a b) (date i m-1) (target i+↑(date i m-1:Nat))

theorem actual (i m : Nat) (a b : Bool) :
    after i (instant i m a b)=output i m a b ∧
    before i (instant i m a b)=prior i m a b := by
  rw [after,before,instant,←Ruler.add,←Ruler.add,output,prior,date,
    show endAt i m+(rank i/2+2)-1=endAt i m+(rank i/2+1) by omega]
  exact ⟨rfl,rfl⟩

theorem previous (i m : Nat) (a b : Bool) (k : Nat) (l : k≤m) :
    let v := commands i m
    let x := visit v i a b k
    let y := visit v i a b (k+1)
    Reaches x (-2) (rank i) ∧ Reaches y (-2) (rank i) ∧
    probe x (-2) (rank i)=old k b ∧
    HeadContact.write x (-2) (rank i)=(!old k b) ∧
    probe y (-2) (rank i)=HeadContact.write x (-2) (rank i) ∧
    y (ray i)=HeadContact.write x (-2) (rank i) := by
  obtain ⟨h,e⟩ := timed (positive i m) a
  have t := Nat.mul_le_mul_left (2^i) (Nat.succ_le_succ l)
  exact reread h b (by rw [e,countTo];exact Nat.le_trans t (Nat.le_add_right _ _) : 2^i*(k+1)≤_)

theorem branch (i m : Nat) (a b : Bool) :
    let x := instant i m a b
    let y := visit (commands i m) i a b m
    let carry := HeadContact.write y (-2) (rank i)
    x (ray i)=carry ∧ carry=old (m+1) b ∧
    Signal.emitted x=(!a) ∧
    output i m a b=(prior i m a b ^^ guard i carry (!a)) := by
  obtain ⟨h,e⟩ := timed (positive i m) a
  change Restart.Valid (commands i m) (0,a) at h
  have l : 2^i*(m+1)≤Board.count (commands i m) a := by rw [commands,e,countTo];omega
  obtain ⟨p,c,u,f⟩ := launch h b l
  have g : decide (Board.count (commands i m) a=2^i*(m+1))=(!a) := by
    rw [commands,e,countTo];cases a <;> simp
  rw [g] at f
  have q := (previous i m a b m (Nat.le_refl _)).2.2.2.2.2
  dsimp only
  rw [←(actual i m a b).1,←(actual i m a b).2,exactTime]
  exact ⟨q,q.symm.trans u,f,by rw [update p c,q,f]⟩

theorem response (i m : Nat) (b : Bool) :
    (∀z,z<0 → instant i m false b z=instant i m true b z) ∧
    prior i m false b=prior i m true b ∧
    (output i m false b≠output i m true b ↔ rank i%2=1 ∨ old (m+1) b=false) := by
  obtain ⟨h,e⟩ := timed (positive i m) false
  obtain ⟨r,g⟩ := timed (positive i m) true
  have t := separate (i:=i) (m:=m+1) h r b (by rw [e];rfl)
    (by rw [g,countTo];exact Nat.lt_succ_self _)
  dsimp only at t
  rw [←(actual i m false b).1,←(actual i m true b).1,←(actual i m false b).2,
    ←(actual i m true b).2,exactTime,exactTime]
  exact ⟨t.1,t.2.2.2⟩

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
