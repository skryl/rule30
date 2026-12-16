import Rule30.CopperGuardArrival

/-!
Forward-only temporal cursors on the physical Guard installation.
A report lands exactly at the first flagged Queue visit. This is
a read-only external protocol with unbounded cursor separations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open Plan (Target)
open Queue (panel launch)
open Queue.Echo (Trace Launch)
open CTS (initial next)
open Siren (First after)

variable (p : Target) (w : Word)

def records : Trace := fun n =>
  Ruler.frame (input p w) ((panel (target p).prog).P*n)

def Heard (T : Nat) := Reports p.prog.size (width p) (records p w) 0 0 0 T

theorem startRow : Launch (target p).prog (records p w) 0 0 (encode w) := by
  intro n
  have a : input p w=Queue.install (target p).prog 0 (encode w) := Queue.encoded ..
  rw [Nat.zero_add,records,a]
  exact (panel (target p).prog).clock (launch 0 (encode w)) n

theorem detects :
    Halts next p.marked (initial p.prog w) ↔ ∃ T, Heard p w T := by
  rw [Seal.begin]
  have a : (Bell.phase p 0).val=0 := Nat.zero_mod _
  constructor
  · intro h
    obtain ⟨T,g⟩ := route (startRow p w) (r:=0) (by unfold Near;decide : Near 0 0 0) h
    rw [a] at g
    exact ⟨T,g⟩
  rintro ⟨T,g⟩
  exact sound (startRow p w) (by unfold Near;decide : Near 0 0 0) g a.symm

theorem exactVisit (i T : Nat) (f : First p (initial p.prog w) i) (g : Heard p w T) :
    let t := (panel (target p).prog).P*T
    At p w (4*i+4) t ∧ High p w t ∧
      ∀ m<4*i+4, ∀ u, At p w m u → ¬High p w u := by
  obtain ⟨⟨t,z,l⟩,a⟩ := firstReading p w i f
  obtain ⟨_,n,rfl,y⟩ := clock p w z
  rw [Seal.begin] at f
  have d := arrival (startRow p w) (by unfold Near;decide : Near 0 0 0)
    (by rw [show (Bell.phase p 0).val=0 from Nat.zero_mod _];exact g) f
  have e := d.here
  rw [Nat.zero_add,show 12*(i+1)=3*(4*i+4) by omega,←source,
    Queue.install,Queue.Panel.deck,←y] at e
  have b := startRow p w T
  rw [Nat.zero_add] at b
  have u := uniqueAge _ (b.symm.trans e)
  have h : T=n := by omega
  rw [h]
  exact ⟨z,l,a⟩

theorem unique {T U : Nat} (a : Heard p w T) (b : Heard p w U) : T=U :=
  Reports.unique a b

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
