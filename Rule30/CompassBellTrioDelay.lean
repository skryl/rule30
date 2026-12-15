import Rule30.CompassBellTrioPhase
import Rule30.CompassBellSyncVisit
import Rule30.CompassBellDuetVisit

/-!
A contact can come arbitrarily late. Remember only the lag modulo
26. All three physical samples are still available within the next
32 ordinary ticks. The fourth is available as well.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Trio
open Ruler (frame)
open Pulse (Word)
open Plan (Target)
open HeadPilot (live)

def wait (o : Bool) (h : Nat) := (26+Duet.wait o-h%26)%26
def read (o : Bool) (h : Nat) (x : Row) := port (frame x (h+wait o h))

theorem short (o : Bool) (h : Nat) : wait o h+4<32 := by unfold wait; omega

theorem periodic (s t a : Nat) (e : (32*s+1+t)%26=(32*a+1)%26) :
    port (frame (live s) t)=port (live a) := by
  have u (k : Nat) (i : Int) (h : 0≤i) :
      frame (frame (live s) t) k i=frame (live a) k i := by
    rw [live,live,←Ruler.add,←Ruler.add,←Ruler.add,HeadPilot.mod26 _ _ h,
      show (32*s+1+(t+k))%26=(32*a+1+k)%26 by omega,←HeadPilot.mod26 _ _ h]
  rw [port,port,u 1 9 (by decide),u 2 8 (by decide),u 3 7 (by decide)]

theorem afterDelay (p : Target) (z j : Nat) (w : Word) (h : Nat) :
    read (odd j) h (Duet.delayed p z j w)=status (armed p j) w.head? := by
  rw [read,Duet.delayed,←command p z j w,row]
  apply periodic
  have u := alternates j
  cases g : odd j <;> rw [g] at u <;> simp only [wait,Duet.wait,sign,
    Bool.false_eq_true,ite_true,ite_false] at u ⊢ <;> omega

theorem afterShift (p : Target) (z j : Nat) (w : Word) :
    let e := odd (j+w.length)
    port (Sync.view z (odd j) e (Sync.rowAt p z j w))=
      status (armed p j) w.head? := by
  dsimp only
  rw [Sync.view,Sync.rowAt,Sync.age,←command p z j w,row]
  apply periodic
  have u := alternates j
  have v := Sync.residueBase z (j+w.length)
  unfold Sync.wait
  omega

theorem delayed {p : Target} {z t u n : Nat} {w : Word}
    {a : Duet.Slot p} {d : Duet.Drive p}
    (g : Duet.Visit p z ((code p z).row w) n t u a d) (h : Nat) :
    let v := line ((code p z).row w) (32*t+(h+wait a.odd h))
    let c := iterateSource CTS.next (CTS.initial p.prog w) n
    head v=c.tape.head? ∧ (marked v=true ↔ p.marked c) := by
  dsimp only
  rw [←physical,Ruler.add]
  change head (read a.odd h (HeadPilot.q.after _ t))=_ ∧
    (marked (read a.odd h (HeadPilot.q.after _ t))=true ↔ _)
  rw [←g.rows.1]
  obtain ⟨j,q,rfl,rfl⟩ := g.state
  simp only [Duet.slot,Duet.desk,afterDelay]
  rw [(decode ..).1,(decode ..).2,armed,decide_eq_true_eq,Plan.Target.marked,q]
  exact ⟨rfl,Iff.rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Trio
