import Rule30.CompassBellApertureReuseCore

/-!
All coordinates refer to the same unmodified orbit unless one
of the diagnostic switches is enabled. The reference n is free.
The three input locations and the four gate sites translate by
24 positions for each additional pair of blocks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse

open Watched.Control (Gap probe)
open Watched.Control.Twelve

def row (n : Nat) (x y z : Bool) : Row :=
  Cargo.runFrom (depth n) (depth n) (payload x y z) probe

def firstTrial (n : Nat) (x y z a g : Bool) : Row :=
  let u := run (row n x y z) 3
  if g then Watched.flip u (site n 18)
  else if a then Watched.flip u (site n 16) else u

def secondTrial (n : Nat) (x y z a b g : Bool) : Row :=
  let u := run (firstTrial n x y z a g) 3
  if g then u else if b then Watched.flip u (site n 21) else u

private theorem one (n k w j : Nat) :
    run (lane n k w) 1 (site n (j+1))=(Watched.tick false w).testBit (j+1) := by
  rw [run,run,step,show site n (j+1)-1=site n j by unfold site;omega,
      show site n (j+1)+1=site n (j+2) by unfold site;omega,read,read,read,Watched.tick_next]

private theorem second (n k w j : Nat) :
    run (lane n k w) 2 (site n (j+2))=(two w).testBit (j+2) := by
  rw [run,step,show site n (j+2)-1=site n (j+1) by unfold site;omega,
      show site n (j+2)+1=site n (j+3) by unfold site;omega,
      one n k w j,one n k w (j+1),one n k w (j+2),two,Watched.tick_next (Watched.tick false w) true (j+1)]

private theorem third (n k w j : Nat) :
    run (lane n k w) 3 (site n (j+3))=(go 1 w).testBit (j+3) := by
  change run _ _ _=(Watched.tick true (two w)).testBit (j+3)
  rw [run,step,show site n (j+3)-1=site n (j+2) by unfold site;omega,
      show site n (j+3)+1=site n (j+4) by unfold site;omega,
      second n k w j,second n k w (j+1),second n k w (j+2),Watched.tick_next (two w) true (j+2)]

theorem initial (n : Nat) (x y z : Bool) :
    Gap (row n x y z) 3 (lane n 9 (go 1 (send x y z))) := by
  rw [row,start]
  exact crossing n 9 (local_input x y z).2.2.2.2.1

theorem inputs (n : Nat) (x y z : Bool) :
    let u := row n x y z
    u (site n 19)=x ∧ u (site n 13)=y ∧ u (site n 21)=z ∧
    run u 2 (site n 18)=true ∧
    run u 3 (site n 16)=(x ^^ y) ∧ run u 3 (site n 18)=x := by
  obtain ⟨p,q,r,s,_,t,u⟩ := local_input x y z
  dsimp only
  rw [(initial n x y z).eq,read,read,row,start,read,read,read,second n 10 _ 16]
  exact ⟨q,p,r,s,t,u⟩

theorem setup (n : Nat) (x y z a g : Bool) :
    firstTrial n x y z a g=lane n 9 (three x y z a g) := by
  rw [firstTrial,(initial n x y z).eq,three]
  cases g <;> cases a <;> simp only [if_false,if_true,Bool.false_eq_true,edit]

theorem branch (n : Nat) (x y z a g : Bool) :
    Gap (firstTrial n x y z a g) 3 (lane n 8 (go 1 (three x y z a g))) := by
  rw [setup]
  exact crossing n 8 (local_second x y z a g).1

theorem comparison (n : Nat) (x y z a g : Bool) :
    let u := firstTrial n x y z a g
    u (site n 16)=gateA x y (a && !g) ∧ u (site n 18)=(x ^^ g) ∧
    run u 3 (site n 21)=(!(u (site n 18) ^^ z)) := by
  dsimp only
  rw [(branch n x y z a g).eq,setup,read,read,read]
  exact (local_second x y z a g).2

theorem staged (n : Nat) (x y z a b g : Bool) :
    secondTrial n x y z a b g=lane n 8 (six x y z a b g) := by
  rw [secondTrial,(branch n x y z a g).eq,six]
  cases g <;> cases b <;> simp only [if_false,if_true,Bool.false_eq_true,edit]

theorem coincidence (n : Nat) (x y z a b : Bool) :
    let u := secondTrial n x y z a b false
    let v := run u 2
    u (site n 21)=gateB x z b ∧
    v (site n 17)=true ∧ v (site n 18)=gateA x y a ∧ v (site n 19)=gateB x z b ∧
    run u 3 (site n 18)=joined x y z a b := by
  dsimp only
  rw [staged,read,second n 8 _ 15,second n 8 _ 16,second n 8 _ 17,third n 8 _ 15]
  exact local_join x y z a b

theorem ordinary (n : Nat) (x y z : Bool) :
    secondTrial n x y z false false false=run (row n x y z) 6 := by
  change run (run _ 3) 3=_
  exact (run_add _ 3 3).symm

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse
