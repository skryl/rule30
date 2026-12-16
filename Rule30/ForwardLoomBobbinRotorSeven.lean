import Rule30.ForwardLoomBobbinRotorTruth
import Rule30.ForwardLoomBobbinRotorLaunch

/-! The seven-sweep cut begins 136 commands into the short raw
period. Seven whole generations occupy five ordinary periods. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Rotor
open HiddenTile.Ivy.Fifo (Word line)

def cut := State.mk 3
  [4,0,3,4,1,2,1,2,3,3,4,2,3,4,2,1,3,3,4,1,3,4,3,4,2,4,2,0,1,4]

theorem align :
    (line source (seed 0) 136).length=122 ∧ read (seed 0) 136=cut := by
  have a := midway 0
  have e : line source (seed 0) 125=link.take 11++(link.drop 11++children middle) := by
    rw [a,copies,List.nil_append,←List.append_assoc,List.take_append_drop]
  have f := sweep (x:=link.take 11) e
  rw [show (link.take 11).length=11 by decide +kernel] at f
  change line source (seed 0) 136=_ at f
  rw [read,f]
  decide +kernel

def when : Nat → Nat
  | 0 => 136
  | j+1 => when j+(line source (seed 0) (when j)).length

def state (j : Nat) : Snapshot := (when (j+1),read (seed 0) (when j))

theorem successor (j : Nat) : state (j+1)=next (state j) := by
  unfold state next
  dsimp only
  rw [width.eq,Chain.fast.eq]
  have e : line source (seed 0) (when (j+1))=children (read (seed 0) (when j)).ones :=
    produced _ _
  rw [show when (j+1+1)=when (j+1)+(line source (seed 0) (when (j+1))).length from rfl,e]
  exact Prod.ext rfl (generation _ _)

theorem running (j : Nat) : state j=run (258,cut) j := by
  have aux (i j : Nat) : state (i+j)=run (state i) j := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [show i+(j+1)=i+1+j by omega,ih,run,←successor]
  have e : state 0=(258,cut) := by
    rw [state,when,when,when,align.1,align.2]
  simpa only [Nat.zero_add,e] using aux 0 j

theorem firstSeven :
    (List.range 7).map (fun j=>((run (258,cut) j).1,(run (258,cut) j).2.write))=
    [(258,3),(376,1),(499,4),(624,4),(747,2),(861,1),(986,1)] := by
  decide +kernel

theorem datesSeven :
    (List.range 7).map (fun j=>(when (j+1),(read (seed 0) (when j)).write))=
    [(258,3),(376,1),(499,4),(624,4),(747,2),(861,1),(986,1)] := by
  rw [←firstSeven]
  apply List.map_congr_left
  intro j _
  exact congrArg (fun s : Snapshot=>(s.1,s.2.write)) (running j)

theorem turnsSeven : turns cut 7=cut := by
  rw [←Chain.advance.eq]
  decide +kernel

theorem shifted (j : Nat) :
    when (7+j)=850+when j ∧
    line source (seed 0) (when (7+j))=line source (seed 0) (when j) := by
  have v (i : Nat) : when (7+i)=850+when i := by
    induction i with
    | zero =>
      change (state 6).1=986
      rw [running]
      decide +kernel
    | succ i ih =>
      rw [Nat.add_succ,when,ih,when,show line source (seed 0) (850+when i)=line source (seed 0) (when i) from (periodic 0 5 _).2,Nat.add_assoc]
  exact ⟨v j,by rw [v];exact (periodic 0 5 _).2⟩

theorem daughterResult (x y : Bool) (k : Nat) :
    line source (daughter x y) k=[] ↔ (x && y)=true ∧ 15025≤k := by
  rw [←(Exact.after (by rfl : phase 170=0) (regenerate x y) k).2,exhaust]
  exact and_congr Iff.rfl (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Rotor
