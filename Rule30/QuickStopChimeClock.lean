import Rule30.QuickStopChimeInput

/-! The pair at sites 70 and 66 in the moving frame is a
literal two-bit field. For each possible two-bit tape at
command two, its matching age reads exactly that pair. -/
namespace Rule30.Quick.Stop.Free.Port.Chime
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)

def pair (x : Row) : Bool × Bool := (x 70,x 66)

def atAge (a b : Bool) := 29+8*a.toNat+16*b.toNat

theorem actual (b : Bool) (n : Nat) : (clock b).row n=frame (start b) (2*n) := rfl

theorem raw (b : Bool) (i : Nat) : Binary.Report (clock b) [0,2,3] 1 i 0 ↔
    target.marked (current b i) :=
  (Binary.markedStep (clock b) (p:=target) (loaded b) (Binary.start _ (w:=tape b) rfl) i).symm

theorem first (b : Bool) :
    ¬Binary.Report (clock b) [0,2,3] 1 0 0 ∧
    (Binary.Report (clock b) [0,2,3] 1 1 0 ↔ b=true) := by
  rw [raw,raw]
  unfold Plan.Target.marked
  cases b <;> decide +kernel

theorem initial (b : Bool) :
    start b 73=false ∧ start b 71=b ∧
    (∀ k w,Binary.parse (clock b) 5 (start b) k w=true ↔ 0=k ∧ w=tape b) ∧
    (∀ d,Binary.Move (clock b) [0,2,3] (start b) d ↔ d=3) := by
  have e : (clock b).E+0=Binary.age 0 (false::[b]) := rfl
  have r : (false::[b]).length≤Binary.capacity (clock b) 5 0 := Binary.room (w:=tape b) rfl _
  have h : (clock b).row 0=start b := by rw [actual,Ruler.origin]
  refine ⟨?_,?_,?_,?_⟩
  · cases b <;> decide
  · cases b <;> decide
  · rw [←h];exact Binary.parsed _ e r
  rw [←h];exact Binary.rawMove _ (loaded b) e r

theorem writer (b : Bool) :
    (current b 1).tape=[b] ∧ run (start b) 6 77=(!b) ∧
    (∀ k w,Binary.parse (clock b) 5 (frame (start b) 6) k w=true ↔ 1=k ∧ w=[b]) ∧
    (∀ d,Binary.Move (clock b) [0,2,3] (frame (start b) 6) d ↔ d=if b then 50 else 6) := by
  have e : (clock b).E+3=Binary.age 1 [b] := by cases b <;> decide
  have r : [b].length≤Binary.capacity (clock b) 5 1 := by cases b <;> decide
  have h : (clock b).row 3=frame (start b) 6 := rfl
  refine ⟨rfl,?_,?_,?_⟩
  · have g : run (start b) 6 77= _ := (upper b).run 6 32
    rw [g]
    cases b <;> decide
  · rw [←h];exact Binary.parsed _ e r
  rw [←h]
  intro d
  have g := Binary.rawMove _ (loaded b) e r d
  cases b <;> exact g

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

private theorem digits (n : Nat) : pair ((clock true).row n)=
    ((Watched.Control.Motion.Vault.Ray.walk (word true) (2*n)).testBit 31,
     (Watched.Control.Motion.Vault.Ray.walk (word true) (2*n)).testBit 27) :=
  Prod.ext ((upper true).run (2*n) 31) ((upper true).run (2*n) 27)

theorem literal (a b : Bool) :
    let c := clock true
    let n := atAge a b
    c.E+n=Binary.age 2 [a,b] ∧ pair (c.row n)=(a,b) ∧
      ∀ k w,Binary.parse c 5 (c.row n) k w=true ↔ 2=k ∧ w=[a,b] := by
  have e : (clock true).E+atAge a b=Binary.age 2 [a,b] := by cases a <;> cases b <;> decide
  have r : [a,b].length≤Binary.capacity (clock true) 5 2 := by
    change 2≤(clock true).E.log2+8
    omega
  refine ⟨e,?_,Binary.parsed _ e r⟩
  rw [digits]
  cases a <;> cases b <;> decide +kernel

theorem generated :
    (current true 0).tape=[false,true] ∧ (current true 1).tape=[true] ∧
    (current true 2).tape=[true,true] ∧
    pair (frame (start true) 6)=(false,false) ∧
    run (start true) 106 176=true ∧ run (start true) 106 172=true ∧
    ∀ k w,Binary.parse (clock true) 5 (frame (start true) 106) k w=true ↔
      2=k ∧ w=[true,true] := by
  have g := (literal true true).2
  rw [show atAge true true=53 by decide,actual,show 2*53=106 from rfl] at g
  refine ⟨rfl,rfl,rfl,?_,?_,?_,g.2⟩
  · have z := digits 3
    rw [actual,show 2*3=6 from rfl] at z
    rw [z]
    decide +kernel
  · have v := congrArg Prod.fst g.1
    simp only [pair,frame,Prod.fst] at v
    rwa [show (70:Int)+↑(106:Nat)=176 by decide] at v
  have v := congrArg Prod.snd g.1
  simp only [pair,frame,Prod.snd] at v
  rwa [show (66:Int)+↑(106:Nat)=172 by decide] at v

end Rule30.Quick.Stop.Free.Port.Chime
