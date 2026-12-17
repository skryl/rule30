import Rule30.PentaTollSwiftWakeFullTransfer

/-!
The diagnostic in absolute coordinates. One physical cell is
reversed on row s. Every subsequent comparison uses the original
date-only path. This also states the two possible first carry times.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1500000

def edited (a b c : Bool) (n : Nat) :=
  Stream.flip (run (seed a b c) (time n)) (27-↑(time n))

def readAfter (a b c : Bool) (n d : Nat) :=
  let f := path 28 2
  let s := time n
  let z := edited a b c n
  run z (d+1) (f (s+d+1))=true ∧
    run z d (f (s+d))=false ∧ run z d (f (s+d)-1)=false ∧ run z d (f (s+d)-2)=false

theorem physical (a b c : Bool) (n d : Nat) (i : Int) :
    ray (change a b c n) d i=run (edited a b c n) d (i-↑(time n+d:Nat)) := by
  induction d generalizing i with
  | zero =>
    simp only [ray,run,Nat.add_zero,Int.natCast_zero,Int.sub_zero,change,
      edited,Stream.flip,Int.sub_left_inj]
  | succ d ih =>
    rw [advance,ih,ih,ih,run,step]
    congr 2 <;> omega

theorem observed (a b c : Bool) (n d : Nat) :
    readAfter a b c n d ↔ d=0 ∧ carry a b c=true ∧ sum a b c=false := by
  rw [←effect]
  dsimp only [changedAlarm,hit,readAfter,path]
  rw [physical,physical,physical,physical,←Nat.add_assoc,
    show (↑(lane 28 2 (time n+d)):Int)-1-↑(time n+d:Nat)=
      ↑(lane 28 2 (time n+d))-↑(time n+d:Nat)-1 by omega,
    show (↑(lane 28 2 (time n+d)):Int)-2-↑(time n+d:Nat)=
      ↑(lane 28 2 (time n+d))-↑(time n+d:Nat)-2 by omega]

theorem propagate (a b c : Bool) (h : (a ^^ b)=true) (g : c=true) :
    First (carryAlarm (seed a b c)) 6 := by
  refine ⟨(timing _ _ _ _).mpr (.inl ⟨rfl,h,g⟩),?_⟩
  intro t l e
  rcases (timing a b c t).mp e with e|e <;> omega

theorem generate (c : Bool) : First (carryAlarm (seed true true c)) 14 := by
  refine ⟨(timing _ _ _ _).mpr (.inr ⟨by decide,by decide,rfl⟩),?_⟩
  intro t l e
  rcases (timing true true c t).mp e with ⟨_,r,_⟩|e
  · contradiction
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
