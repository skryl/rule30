import Rule30.QueueDialSweepInstall

/-! Every wire at or above the output pair is retained permanently. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
open HiddenTile
set_option maxRecDepth 4096

open Frontier (cut flight)
open Frontier.Uniform (stages arrival)
open Duet (Entry lay)
variable (w : Word) (b : Bool)

private theorem joint {x x' y y' : Row} {j : Int} {e p : Bool}
    (a : Entry x j (lay j p y) e) (d : Entry x' j (lay j p y') e)
    (u : ∀ i≥j, x i=x' i) (i : Int) (h : j-7≤i) :
    run x 9 i=run x' 9 i := by
  apply light_cone
  intro r l _
  by_cases f : j≤r
  · exact u r f
  by_cases z : r=j-1
  · rw [z,a.2.1,d.2.1]
  rw [a.1 _ (by omega),d.1 _ (by omega),Duet.lay,Duet.lay,if_neg (by omega),if_neg (by omega)]

theorem past (i : Int) (l : 0≤i) :
    frame (chain w b) (9*w.length+9) i=frame (Frontier.train w b) (9*w.length+9) i := by
  have h : ∀ i≥Frontier.edge w.length, chain w b i=Frontier.train w b i := by
    intro j a
    simp only [chain,Frontier.train,if_neg (Int.not_lt.mpr a)]
  have d := stages (entry w b) (Frontier.input w b) (Duet.low _ _ _) (Duet.low _ _ _) h
  rw [frame,frame,run_add,run_add]
  exact joint (last w b) (Frontier.lastGate w b) d _ (by unfold Frontier.last Frontier.edge;omega)

private theorem lowerStage {x y : Row} {j : Int} {e : Bool}
    (a : Duet.Entry x j (Duet.lay j false y) e) :
    ∀ i<j-7, run x 9 i=y i := by
  apply HiddenTile.Restart.realized (j:=j-7) (t:=0) (d:=9) (c:=Duet.drive)
  · intro i l
    rw [run,a.1 _ (by omega),Duet.lay,if_pos (by omega)]
  intro t l
  rw [show j-7-↑(9:Nat)-↑(0:Nat)=j-16 by omega,Nat.zero_add]
  exact (a.trace t).trim (by omega) ((Duet.checked false e (Duet.tail x j)).1 ⟨t,l⟩)

variable (w : Word) (b : Bool)

theorem installedBarrier (i : Int) (l : i<0) :
    frame (chain w b) (9*w.length+9) i=barrier w.length i := by
  have h : Duet.Entry (run (chain w b) (9*w.length)) (Frontier.last w.length)
      (Duet.lay (Frontier.last w.length) false (terminal w.length)) (Duet.fold w (!b)) :=
    last w b
  rw [frame,run_add,lowerStage h _ (by unfold Frontier.last Frontier.edge;omega),terminal,Int.add_sub_cancel]

theorem released (i : Int) (l : -1≤i) :
    frame (chain w b) (Frontier.ready w.length) i=Frontier.pulse w b i := by
  have q : ∀ k≥ -1,
      frame (chain w b) (9*w.length+9) k=frame (Frontier.train w b) (9*w.length+9) k := by
    intro k a
    by_cases h : 0≤k
    · exact past w b _ h
    have u : k= -1 := by omega
    have p : Duet.Entry (run (Frontier.train w b) (9*w.length)) (Frontier.last w.length)
        (Duet.lay (Frontier.last w.length) false Frontier.high) (Duet.fold w (!b)) := Frontier.lastGate w b
    rw [u,installedBarrier _ _ _ (by omega),guard,frame,run_add,
      lowerStage p _ (by unfold Frontier.last Frontier.edge;omega)]
    rfl
  rw [Frontier.pulse,show Frontier.ready w.length=9*w.length+9+1 by unfold QueueVeto.Frontier.ready;omega,
    HiddenTile.advance _ (9*w.length+9) i,HiddenTile.advance (Frontier.train w b) (9*w.length+9) i,
    q _ l,q _ (by omega),q _ (by omega)]

theorem prepared (i : Int) (l : i<0) :
    frame (chain w b) (Frontier.ready w.length) i=corridor w.length i := by
  by_cases g : -1≤i
  · rw [released _ _ _ g,(Frontier.release w b).1 _ l,low _ _ (by
      have a : 0<Frontier.half w.length := Nat.two_pow_pos _
      unfold cut flight;omega)]
  rw [show Frontier.ready w.length=9*w.length+9+1 by unfold QueueVeto.Frontier.ready;omega,HiddenTile.advance,
      installedBarrier _ _ _ l,installedBarrier _ _ _ (by omega),←fromWest _ _ l,
      HiddenTile.advance (barrier w.length) 0 i,Ruler.origin]
  by_cases h : i+2<0
  · rw [installedBarrier _ _ _ h]
  rw [localRule,localRule,show i+1= -1 by omega,guard]
  simp

theorem stockAt (i : Int) (l : i<cut w.length) :
    frame (chain w b) (Frontier.ready w.length+flight w.length) i=plate w.length i := by
  rw [Ruler.add,←due _ _ l,frame,frame]
  exact light_cone (fun k _ g => prepared w b k (by unfold cut at l;omega))

theorem duration (n : Nat) :
    Frontier.Uniform.launch n+Frontier.ready n=Strike.pick n ∧
    Strike.pick n+flight n=arrival n := by
  have := Frontier.Uniform.duration n
  have := Strike.priced n
  have := Strike.epochBound n
  unfold Frontier.Uniform.arrival flight at *
  rw [Frontier.twice] at *
  omega

theorem upperAt (i : Int) (h : cut w.length≤i) :
    frame (line w b) (Strike.pick w.length) i=Frontier.pulse w b i := by
  rw [←(duration _).1,Ruler.add,staged]
  by_cases a : 0≤i
  · exact released _ _ _ (by omega)
  rw [prepared _ _ _ (by omega),low _ _ h,(Frontier.release w b).1 _ (by omega)]

theorem lowerAt (i : Int) (h : i<cut w.length) :
    frame (line w b) (arrival w.length) i=plate w.length i := by
  rw [←Frontier.Uniform.duration,Ruler.add,staged,stockAt _ _ _ h]

theorem header (i : Int) (h : Frontier.crown w.length≤i) :
    line w b i=Frontier.train w b i := by
  rw [line,Frontier.Uniform.east _ _ _ _ _ _ h,above _ _ _ h]

theorem preserved (i : Int) (l : cut w.length≤i) : line w b i=Frontier.Uniform.line w b i := by
  have f : Edge.Finite (Frontier.train w b) := Edge.bounded (z:=1) (a:=Frontier.crown w.length) (Frontier.header w b)
  obtain ⟨q,z⟩ := f
  apply Edge.previous (x:=line w b) (y:=Frontier.Uniform.line w b)
    (t:=Frontier.Uniform.launch w.length+Frontier.ready w.length)
    (a:=cut w.length) _ _ _ _ l
  · refine ⟨max q (Frontier.crown w.length),fun j h => ?_⟩
    rw [header _ _ _ (by omega),z _ (by omega)]
  · refine ⟨max q (Frontier.crown w.length),fun j h => ?_⟩
    rw [Frontier.Uniform.upper _ _ _ (by omega),z _ (by omega)]
  intro j h
  rw [Frontier.Uniform.upperAt _ _ _ h,(duration _).1,upperAt _ _ _ h]


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
