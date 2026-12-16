import Rule30.QueueVetoWindowDates

/-! A literal-pin scan clocked only by width and a free phase.
Each choice is made after the marked command has launched, with
no evaluation of the scan in the data installer. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192
open CyclicScan
open Frontier (edge crown high last)

def corridor (n : Nat) := Copper.stitch (fun _ => false)
  (Frontier.Dual.strip (cut n-3)) (cut n) (flight n)
def barrier (n : Nat) := Copper.stitch high (corridor n) 0 1
def outlet (n : Nat) : Row := fun i => barrier n (i-↑(9*n+9:Nat))
def stageGate (n : Nat) := Duet.lay (last n) false (outlet n)
def pins (w : Word) := Duet.prepare (edge w.length) w (stageGate w.length)
def layout (w : Word) : Row := fun i =>
  if i<edge w.length then pins w i else true
def top (n : Nat) : Row := fun i => socket.base (i-crown n)
def line (w : Word) (k : Nat) := Copper.stitch (top w.length) (layout w)
  (crown w.length) (opening w.length k)
def scanned (w : Word) (k : Nat) := frame (line w k) (opening w.length k)
def signal (w : Word) (k : Nat) := frame (line w k) (release w.length k)

theorem gap (n : Nat) : 0<flight n ∧ cut n≤ -2 := by
  have g := enough n
  have d := duration n
  unfold cut;omega

theorem guard (n : Nat) : barrier n (-1)=true := by
  have h : frame (barrier n) 1 (-1)=corridor n (-1) := Copper.lower _ _ _ _ _ (by decide)
  have e : corridor n (-1)=false := Copper.upper _ _ _ _ _ (by have := gap n;omega)
  have g : barrier n (-1+1)=true := Copper.upper _ _ _ _ _ (by decide)
  rw [e,HiddenTile.advance,Ruler.origin,g,localRule] at h
  simpa using h

variable (w : Word) (k : Nat)

theorem startPins : Duet.Entry (scanned w k) (edge w.length) (pins w) true := by
  have z (i : Int) (l : i≤edge w.length) : scanned w k i=layout w i :=
    Copper.lower _ _ _ _ _ (by unfold crown;omega)
  refine ⟨fun i h => by rw [z _ (by omega),layout,if_pos (by omega)],?_,?_⟩
  · rw [z _ (by omega),layout,if_pos (by omega)]
    exact Duet.prepare.reserve _ _ _ (Duet.low _ _ _)
  rw [z _ (by omega),layout,if_neg (by omega)]

theorem endGate :
    Duet.Entry (run (scanned w k) (9*w.length)) (last w.length)
      (stageGate w.length) (Duet.fold w true) :=
  Duet.Entry.through (startPins w k) (Duet.low _ _ _)

theorem installed (i : Int) (l : i<0) :
    frame (scanned w k) (9*w.length+9) i=barrier w.length i := by
  have h := endGate w k
  have a : ∀j<last w.length-7,run (run (scanned w k) (9*w.length)) 9 j=outlet w.length j := by
    apply HiddenTile.Restart.realized (j:=last w.length-7) (t:=0) (d:=9) (c:=Duet.drive)
    · intro j e
      rw [run,h.1 _ (by omega),stageGate,Duet.lay,if_pos (by omega)]
    intro t e
    rw [show last w.length-7-↑(9:Nat)-↑(0:Nat)=last w.length-16 by omega,Nat.zero_add]
    exact (h.trace t).trim (by omega) ((Duet.checked false _ _).1 ⟨t,e⟩)
  rw [frame,run_add,a _ (by unfold last edge;omega),outlet,Int.add_sub_cancel]

theorem ready : signal w k=frame (scanned w k) (9*w.length+10) := by
  rw [signal,scanned,←Ruler.add,←opened w.length k];rfl

theorem exposed : signal w k (-1)=false ∧ signal w k 0=parity w ∧
    signal w k 1=false ∧ signal w k 2=(!parity w) := by
  have p := endGate w k
  let j := last w.length
  let t := 9*w.length
  let y := run (scanned w k) t
  let fake : Row := fun i => if i<j-16 then Frontier.gate j i else y i
  have r : Duet.Entry fake j (Frontier.gate j) (Duet.fold w true) := by
    refine ⟨fun i f => ?_,?_,?_⟩
    · rw [show fake i=(if i<j-16 then Frontier.gate j i else y i) from rfl]
      split
      · rfl
      rename_i z
      rw [show y i=stageGate w.length i from p.1 _ f,stageGate,Frontier.gate,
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
    have h := installed w k (-1) (by decide)
    rw [frame,run_add,guard] at h
    rw [show i=j-16-1 by omega,m,frame,
      show j-16-1+↑(9:Nat)= -1+↑(9*w.length+9:Nat) by unfold t at idn;omega]
    exact h
  have copied (i : Int) (l : -1≤i) :
      signal w k i=frame fake 10 (↑t+i) := by
    have eq := Ruler.same g 1 (↑t+i) (by omega)
    rw [←Ruler.add,←Ruler.add] at eq
    rw [ready,frame,show 9*w.length+10=t+10 by rfl,run_add,
      show i+↑(t+10:Nat)=↑t+i+↑(10:Nat) by omega]
    exact eq
  have d := Frontier.drop r
  rw [idn] at d
  rw [copied _ (by decide),copied _ (by decide),copied _ (by decide),copied _ (by decide),
    Int.add_zero,d.1 _ (by omega),d.2.1,d.2.2.1,d.2.2.2,Frontier.folded,Parity.bit,
    Bool.xor_true,Bool.not_not,parity]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem below (i : Int) (l : i<0) : signal w k i=corridor w.length i := by
  by_cases u : i= -1
  · rw [u,(exposed w k).1]
    rw [corridor,Copper.upper _ _ _ _ _ (by have := gap w.length;omega)]
  have a : frame (barrier w.length) 1 i=corridor w.length i :=
    Copper.lower _ _ _ _ _ l
  rw [ready,show 9*w.length+10=9*w.length+9+1 by omega,HiddenTile.advance,
    installed _ _ _ l,installed _ _ _ (by omega),←a,HiddenTile.advance _ 0,Ruler.origin]
  by_cases h : i+2<0
  · rw [installed _ _ _ h]
  rw [show i+1= -1 by omega,guard,localRule,localRule]
  simp

end Rule30.QueueVeto.Window
