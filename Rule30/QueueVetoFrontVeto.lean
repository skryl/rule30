import Rule30.QueueVetoFrontEdit

/-! For the fixed cut a single diagnostic at ANY point on
the incoming physical signal, including its initial release,
reverses the all-time alarm verdict. -/
namespace Rule30.QueueVeto.Frontier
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

private theorem transmit {x : Row} (d : Nat) (j : Int)
    (blank : ∀ i≥j-2*↑d, i<j → x i=false) :
    frame x d (j-2*↑d)=x j := by
  induction d generalizing x j with
  | zero => simp [Ruler.origin]
  | succ d ih =>
    have h : ∀ i≥j-2-2*↑d, i<j-2 → frame x 1 i=false := by
      intro i l m
      rw [HiddenTile.advance,Ruler.origin,blank _ (by omega) (by omega),
        blank _ (by omega) (by omega),blank _ (by omega) (by omega)]
      rfl
    rw [show j-2*↑(d+1:Nat)=j-2-2*↑d by omega,Nat.add_comm d 1,Ruler.add,ih _ h,
      HiddenTile.advance,Ruler.origin,blank _ (by omega) (by omega),
      blank _ (by omega) (by omega),show j-2+2=j by omega]
    simp [localRule]

variable (w : Word) (b : Bool)

theorem exposure (u : Nat) (l : u≤flight w.length) :
    point fixed w b (base w b+u) (-2*↑u)=aim fixed w b (base w b+u) := by
  have z : point fixed w b (base w b+flight w.length) (-2*↑(flight w.length))=
      origin w.length := align fixed w b
  have f : (fixed w b).tick=base w b+flight w.length := rfl
  unfold aim
  rw [f]
  unfold point at *
  omega

theorem literal (u : Nat) (l : u≤flight w.length) :
    run (start fixed w b) (base w b+u) (aim fixed w b (base w b+u))=bit w b := by
  rw [←exposure w b u l,surface _ _ _ _ _ (by
    change -2*↑(flight w.length)≤ -2*(↑u:Int)
    omega)]
  have h := advance (initial w b) u
  cases e : bit w b <;> rw [e] at h
  · exact h.1.1 _ (by change -2*(↑u:Int)<2-2*↑u;omega)
  have q := h.1.2
  rwa [show lead true-2*↑u= -2*(↑u:Int) by unfold lead;simp;omega] at q

theorem emptyWest (u : Nat) (l : u≤flight w.length) (i : Int)
    (a : aim fixed w b (base w b+u)-2*↑(flight w.length-u)≤i)
    (g : i<aim fixed w b (base w b+u)) :
    run (start fixed w b) (base w b+u) i=false := by
  rw [←exposure w b u l] at a g
  let r := i-↑(base w b+u)+site fixed w b
  have h : (fixed w b).ray≤r ∧ r< -2*(↑u:Int) := by
    change -2*↑(flight w.length)≤r ∧ _
    unfold point at a g
    unfold r
    omega
  have s := surface fixed w b u r h.1
  rw [show point fixed w b (base w b+u) r=i by unfold r point;omega] at s
  rw [s]
  apply (advance (initial w b) u).1.1
  have : 0≤lead (bit w b) := by unfold lead;split <;> decide
  omega

theorem reverses (u : Nat) (l : u≤flight w.length) : Reversed fixed w b (base w b+u) := by
  have f : (fixed w b).tick=base w b+flight w.length := rfl
  apply reverse _ _ _ (by omega)
  let j := aim fixed w b (base w b+u)
  let x := run (start fixed w b) (base w b+u)
  have g : ∀ i≥j-2*↑(flight w.length-u), i<j → Copper.flip x j i=false := by
    intro i a m
    rw [Copper.flip,if_neg (by omega)]
    exact emptyWest w b u l i a m
  have q := transmit _ j g
  have z : j=origin w.length+↑(flight w.length-u) := by unfold j aim;rw [f];omega
  rw [frame,show j-2*↑(flight w.length-u)+↑(flight w.length-u)=origin w.length by omega] at q
  rw [trial,if_neg (by omega),show (fixed w b).tick-(base w b+u)=flight w.length-u by omega]
  refine q.trans ?_
  rw [Copper.flip,if_pos rfl]
  exact congrArg Bool.not (literal w b u l)

end Rule30.QueueVeto.Frontier
