import Rule30.QueueVetoUniformDrive

/-! A width-only receiver attaches directly to the last gate. The
eastern interface at release is the earlier literal XOR result.
Everything strictly west of it is independent of every input bit. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

private theorem west {x y : Row} {j : Int} {e : Bool}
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
    lastInput w b
  rw [frame,run_add,west h _ (by unfold Frontier.last edge;omega),terminal,Int.add_sub_cancel]

theorem released (i : Int) (l : -1≤i) :
    frame (chain w b) (ready w.length) i=pulse w b i := by
  have q : ∀ k≥ -1,
      frame (chain w b) (9*w.length+9) k=frame (train w b) (9*w.length+9) k := by
    intro k a
    by_cases h : 0≤k
    · exact past w b _ h
    have u : k= -1 := by omega
    have p : Duet.Entry (run (train w b) (9*w.length)) (Frontier.last w.length)
        (Duet.lay (Frontier.last w.length) false high) (Duet.fold w (!b)) := lastGate w b
    rw [u,installedBarrier _ _ _ (by omega),guardHigh,frame,run_add,
      west p _ (by unfold Frontier.last edge;omega)]
    rfl
  rw [pulse,show ready w.length=9*w.length+9+1 by unfold ready;omega,
    HiddenTile.advance _ (9*w.length+9) i,HiddenTile.advance (train w b) (9*w.length+9) i,
    q _ l,q _ (by omega),q _ (by omega)]

theorem prepared (i : Int) (l : i<0) :
    frame (chain w b) (ready w.length) i=corridor w.length i := by
  by_cases g : -1≤i
  · rw [released _ _ _ g,(release w b).1 _ l,low _ _ (by
      have a : 0<half w.length := Nat.two_pow_pos _
      unfold cut flight;omega)]
  rw [show ready w.length=9*w.length+9+1 by unfold ready;omega,HiddenTile.advance,
      installedBarrier _ _ _ l,installedBarrier _ _ _ (by omega),←fromWest _ _ l,
      HiddenTile.advance (barrier w.length) 0 i,Ruler.origin]
  by_cases h : i+2<0
  · rw [installedBarrier _ _ _ h]
  rw [localRule,localRule,show i+1= -1 by omega,guardHigh]
  simp

theorem stockAt (i : Int) (l : i<cut w.length) :
    frame (chain w b) (ready w.length+flight w.length) i=stock w.length i := by
  rw [Ruler.add,←due _ _ l,frame,frame]
  exact light_cone (fun k _ g => prepared w b k (by unfold cut at l;omega))

end Rule30.QueueVeto.Frontier.Uniform
