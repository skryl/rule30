import Rule30.QueueVetoCompareBoard

/-! The arbitrary eastern continuation and a fixed pair of
western exit cells let the three-stage tests compose without
data-dependent precomputation. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)
open Frontier (high)

def corridor := Copper.stitch (fun _ => false)
  (Frontier.Dual.strip (b.cut-3)) b.cut b.flight
def barrier := Copper.stitch high b.corridor 0 1
def outlet : Row := fun i => b.barrier (i-↑(33*b.n+9:Nat))
def stageGate := Duet.lay (last b.n) false b.outlet
def pins := prepare (edge b.n) b.ps b.stageGate
def layout : Row := fun i => if i<edge b.n then b.pins i else true
def crown := edge b.n+1
def top : Row := fun i => socket.base (i-b.crown)
def line := Copper.stitch b.top b.layout b.crown b.opening
def scanned := frame b.line b.opening
def signal := frame b.line b.release

theorem guard : b.barrier (-1)=true := by
  have h : frame b.barrier 1 (-1)=b.corridor (-1) := Copper.lower _ _ _ _ _ (by decide)
  have e : b.corridor (-1)=false := Copper.upper _ _ _ _ _ (by have := b.gap;omega)
  have g : b.barrier (-1+1)=true := Copper.upper _ _ _ _ _ (by decide)
  rw [e,HiddenTile.advance,Ruler.origin,g,localRule] at h
  simpa using h

theorem startPins : Duet.Entry (b.scanned) (edge b.n) (b.pins) true := by
  have z (i : Int) (l : i≤edge b.n) : b.scanned i=b.layout i :=
    Copper.lower _ _ _ _ _ (by unfold crown;omega)
  refine ⟨fun i h => by rw [z _ (by omega),layout,if_pos (by omega)],?_,?_⟩
  · rw [z _ (by omega),layout,if_pos (by omega)]
    exact prepare.reserve _ _ _ (Duet.low _ _ _)
  rw [z _ (by omega),layout,if_neg (by omega)]

theorem endGate :
    Duet.Entry (run (b.scanned) (33*b.n)) (last b.n)
      (b.stageGate) (true && b.good) :=
  Compare.through (b.startPins) (Duet.low _ _ _)

theorem installed (i : Int) (l : i<0) :
    frame (b.scanned) (33*b.n+9) i=b.barrier i := by
  have h := b.endGate
  have a : ∀j<last b.n-7,run (run (b.scanned) (33*b.n)) 9 j=b.outlet j := by
    apply HiddenTile.Restart.realized (j:=last b.n-7) (t:=0) (d:=9) (c:=Duet.drive)
    · intro j e
      rw [run,h.1 _ (by omega),stageGate,Duet.lay,if_pos (by omega)]
    intro t e
    rw [show last b.n-7-↑(9:Nat)-↑(0:Nat)=last b.n-16 by omega,Nat.zero_add]
    exact (h.trace t).trim (by omega) ((Duet.checked false _ _).1 ⟨t,e⟩)
  rw [frame,run_add,a _ (by unfold last edge;omega),outlet,Int.add_sub_cancel]

theorem ready : b.signal=frame (b.scanned) (33*b.n+10) := by
  rw [signal,scanned,←Ruler.add,←b.opened];rfl

theorem exposed : b.signal (-1)=false ∧ b.signal 0=b.bad ∧
    b.signal 1=false ∧ b.signal 2=(!b.bad) := by
  have p := b.endGate
  let j := last b.n
  let t := 33*b.n
  let y := run (b.scanned) t
  let fake : Row := fun i => if i<j-16 then Frontier.gate j i else y i
  have r : Duet.Entry fake j (Frontier.gate j) (true && b.good) := by
    refine ⟨fun i f => ?_,?_,?_⟩
    · rw [show fake i=(if i<j-16 then Frontier.gate j i else y i) from rfl]
      split
      · rfl
      rename_i z
      rw [show y i=b.stageGate i from p.1 _ f,stageGate,Frontier.gate,
        Duet.lay,Duet.lay,if_neg z,if_neg z]
    · rw [show fake (j-1)=y (j-1) by unfold fake;rw [if_neg (by omega)]]
      exact p.2.1
    rw [show fake j=y j by unfold fake;rw [if_neg (by omega)]]
    exact p.2.2
  have m : frame fake 9 (j-16-1)=true := by
    have g : ∀i<j-7,run fake 9 i=high i := by
      apply HiddenTile.Restart.realized (j:=j-7) (t:=0) (d:=9) (c:=Duet.drive)
      · intro i h
        rw [run,r.1 _ (by omega),Frontier.gate,Duet.lay,if_pos (by omega)]
      intro t e
      rw [show j-7-↑(9:Nat)-↑(0:Nat)=j-16 by omega,Nat.zero_add]
      exact (r.trace t).trim (by omega) ((Duet.checked false _ _).1 ⟨t,e⟩)
    exact g _ (by omega)
  have idn : j-16=↑t := by unfold j t last edge;omega
  have g (i : Int) (l : j-16-1≤i) : frame y 9 i=frame fake 9 i := by
    by_cases a : j-16≤i
    · exact Ruler.same (a:=i) (fun u h => (if_neg (by omega : ¬u<j-16)).symm) _ _ (Int.le_refl _)
    have h := b.installed (-1) (by decide)
    rw [frame,run_add,guard] at h
    rw [show i=j-16-1 by omega,m,frame,
      show j-16-1+↑(9:Nat)= -1+↑(33*b.n+9:Nat) by unfold t at idn;omega]
    exact h
  have copied (i : Int) (l : -1≤i) :
      b.signal i=frame fake 10 (↑t+i) := by
    have eq := Ruler.same g 1 (↑t+i) (by omega)
    rw [←Ruler.add,←Ruler.add] at eq
    rw [ready,frame,show 33*b.n+10=t+10 by rfl,run_add,
      show i+↑(t+10:Nat)=↑t+i+↑(10:Nat) by omega]
    exact eq
  have d := Frontier.drop r
  rw [idn] at d
  rw [copied _ (by decide),copied _ (by decide),copied _ (by decide),copied _ (by decide),
    Int.add_zero,d.1 _ (by omega),d.2.1,d.2.2.1,d.2.2.2,Bool.true_and,bad,Bool.not_not]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem below (i : Int) (l : i<0) : b.signal i=b.corridor i := by
  by_cases u : i= -1
  · rw [u,(b.exposed).1]
    rw [corridor,Copper.upper _ _ _ _ _ (by have := b.gap;omega)]
  have a : frame (b.barrier) 1 i=b.corridor i :=
    Copper.lower _ _ _ _ _ l
  rw [ready,show 33*b.n+10=33*b.n+9+1 by omega,HiddenTile.advance,
    installed _ _ l,installed _ _ (by omega),←a,HiddenTile.advance _ 0,Ruler.origin]
  by_cases h : i+2<0
  · rw [installed _ _ h]
  rw [show i+1= -1 by omega,guard,localRule,localRule]
  simp

end Board
end Rule30.QueueVeto.Compare
