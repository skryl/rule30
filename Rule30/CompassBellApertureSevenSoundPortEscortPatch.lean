import Rule30.CompassBellApertureSevenSoundPortEscortGap
import Rule30.CompassBellApertureSevenSoundPortEscortReset
import Rule30.WatchHeadCanalWitness

/-!
Assign the launch, eight repair ticks and the new western medium
on successive independent rays. This infinite intermediate lower
half will be retained only through the next unused tap.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Tide (address command crest pivot)
open ForwardLoom.Glass (Covers above higher fixed moved)
open Ruler (frame)

def stamp (i : Nat) := Queue.launch (address i) crest

def when (k : Nat) := if k<188 then 0 else if k<196 then k-57 else 139

def paint (k : Nat) :=
  if k<57 then (0x15b6b43a3761b3:Nat).testBit (56-k)
  else if k<188 then Canal.ground 11 (k-16)
  else if k<196 then drive (k-57) else Canal.ground 8 (k-196)

def set (x : Row) (q : Int) (t : Nat) : Nat → Row
  | 0 => x
  | k+1 => ForwardLoom.Glass.set (set x q t k) (q-↑k) (t+when k) (paint k)

variable (x : Row) (q : Int) (t : Nat)

theorem keeps (m : Nat) (i : Int) (l : q-↑m<i) (n : Nat) (g : m≤n) :
    set x q t n i=set x q t m i := by
  induction n with
  | zero => rw [show m=0 by omega]
  | succ n ih =>
    by_cases z : m=n+1
    · rw [z]
    rw [set,above _ _ _ _ _ (by omega),ih (by omega)]

def line : Row := fun a => set x q t ((q+1-a).toNat) a

theorem fixedAt (k : Nat) :
    frame (line x q t) (t+when k) (q-↑k)=paint k := by
  have h : ∀a≥q-↑k,line x q t a=set x q t (k+1) a := by
    intro a l
    exact (keeps x q t _ _ (by omega) _ (by omega)).symm
  rw [Ruler.same h _ _ (Int.le_refl _),set,ForwardLoom.Glass.fixed]

theorem top (j : Int) (l : q+1≤j) : line x q t j=x j := by
  rw [line,show (q+1-j).toNat=0 by omega,set]

def Ready (x : Row) (q : Int) (t : Nat) :=
  ∀k,frame x (t+when k) (q-↑k)=paint k

theorem Ready.full {y : Row} {p : Int} {s : Nat} (h : Ready y p s) :
    Full (frame y s) p := by
  have a (k : Nat) (l : k<188) :
      frame y s (p-↑k)=paint k := by
    have r := h k
    rwa [when,if_pos l,Nat.add_zero] at r
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro j l
    rw [show p-57+1+↑j=p-↑(56-j:Nat) by omega,a _ (by omega),paint,if_pos (by omega),
      show 56-(56-j)=j by omega]
  · intro j l
    rw [show p-16-↑j=p-↑(16+j:Nat) by omega,a _ (by omega),paint]
    by_cases e : 16+j<57
    · rw [if_pos e]
      have b : ∀z : Fin 41, (0x15b6b43a3761b3:Nat).testBit (56-(16+z.val))=
          Canal.ground 11 z.val := by decide +kernel
      exact b ⟨j,by omega⟩
    rw [if_neg e,if_pos (by omega),show 16+j-16=j by omega]
  · have d := a 0 (by decide)
    rw [Int.natCast_zero,Int.sub_zero] at d
    exact d.trans (by decide)
  · intro j l u
    have d := h (57+j)
    rw [when,if_neg (by omega),if_pos (by omega),paint,if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show 57+j-57=j by omega,Ruler.add,frame,
      show p-↑(57+j:Nat)+↑j=p-57 by omega] at d
    exact d
  intro j
  have d := h (196+j)
  rw [when,if_neg (by omega),if_neg (by omega),paint,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),show 196+j-196=j by omega,Ruler.add,frame,
    show p-↑(196+j:Nat)+↑(139:Nat)=p-57-↑j by omega] at d
  exact d

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
