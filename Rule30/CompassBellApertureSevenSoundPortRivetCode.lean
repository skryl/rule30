import Rule30.CompassBellApertureSevenSoundPortRivetRun
import Rule30.CompassBellApertureSevenSoundPortStrideField
import Rule30.WatchHeadCanalCode

/-! Every eventually-zero list of controls has a finite encoding.
The bound applies even if a disagreement prevents the circuit
from completing the scheduled word. The entire original tape
can be placed in the unrestricted region starting at site 12. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

open Stride (lowerMany)

def Bounded (p : Feed) (k : Nat) := ∀j,k≤j → p j=(false,false)
def leftSize (k : Nat) := 533*(2*k+1)
def first (k : Nat) : Int := 1-↑(leftSize k)
def paper (w : List Bool) (j : Nat) := w[j]?.getD false

def board (p : Feed) (w : List Bool) : Row := fun i=>
  if i≤0 then west (wave p) 0 i
  else if i≤11 then (36:Nat).testBit (i-1).toNat
  else paper w (i-12).toNat

def patch (p : Feed) (k : Nat) (w : List Bool) :=
  List.ofFn fun j : Fin (leftSize k+11+w.length) => board p w (first k+↑j.val)

def code (build : List Bool → Feed) (size : List Bool → Nat) : Encoding where
  left := Canal.wall
  right := ⟨[false],by decide⟩
  start w := first (size w)
  data w := patch (build w) (size w) w

variable {p : Feed} {k : Nat} {w : List Bool}

theorem prepared (p : Feed) (w : List Bool) : Stage (board p w) p := by
  refine ⟨?_,36,by decide,?_⟩
  · intro i
    rw [board,if_pos (by omega)]
    exact initial _ _ i
  intro i l
  rw [board,if_neg (by omega),if_pos (by omega),show ((1:Int)+↑i-1).toNat=i by omega]

theorem archive (p : Feed) (w : List Bool) (j : Nat) :
    board p w (12+↑j)=paper w j := by
  rw [board,if_neg (by omega),if_neg (by omega),show ((12:Int)+↑j-12).toNat=j by omega]

private def idle : Feed := fun t=>(Canal.clock t,false)

private theorem idleSide (j t : Nat) : side idle (j+1) t=field t (j+1) := by
  induction j generalizing t with
  | zero =>
    have a : ∀u : Fin 13,
        Watched.Control.push (Canal.clock (u.val+1)) (Canal.clock u.val,false)=field u.val 1 :=
      by decide +kernel
    have b := a ⟨t%13,by omega⟩
    simp only [Canal.clock,field,Nat.mod_mod,show (t%13+1)%13=(t+1)%13 by omega] at b
    exact b
  | succ j ih =>
    rw [Canal.back t (j+1)]
    change Watched.Control.push (side idle (j+1) (t+1)).1 (side idle (j+1) t)=_
    rw [ih,ih]
    rfl

theorem tail (h : Bounded p k) : Lower (west (wave p) (26*k)) 0 0 := by
  have e (j : Nat) : wave p (26*k+j)=idle (0+j) := by
    have a : ∀u : Fin 26,card false false u.val=idle u.val := by decide +kernel
    have b := a ⟨j%26,by omega⟩
    simp only [idle,Canal.clock,show (j%26)%13=j%13 by omega] at b
    rw [wave,h _ (by omega),show (26*k+j)%26=j%26 by omega,Nat.zero_add]
    exact b
  intro i
  rw [Int.zero_sub,initial,transfer e]
  cases i with
  | zero => rfl
  | succ i => rw [idleSide];rfl

theorem finite (h : Bounded p k) : Lower (west (wave p) 0) (-↑(leftSize k)) 0 := by
  have a := lowerMany (tail h) 8
  have b := lowerMany (backward (by omega) a) 5
  rw [show (0:Int)-41*↑(8:Nat)-41*↑(26*k:Nat)-41*↑(5:Nat)= -↑(leftSize k)
    by unfold leftSize;omega] at b
  exact b.phase (by decide)

theorem encoded (build : List Bool → Feed) (size : List Bool → Nat)
    (g : Bounded (build w) (size w)) : (code build size).row w=board (build w) w := by
  funext i
  rw [Encoding.row]
  simp only [code,patch,List.length_ofFn]
  split
  · rename_i h
    have v := finite g (first (size w)-i-1).toNat
    rw [show -↑(leftSize (size w))-↑(first (size w)-i-1).toNat=i by unfold first at *;omega] at v
    rw [wall_read,board,if_pos (by unfold first at h;omega),v]
  next h =>
    split
    · rw [List.get_eq_getElem,List.getElem_ofFn,
        show first (size w)+↑(i-first (size w)).toNat=i by omega]
    next l =>
      rw [board,if_neg (by unfold first at *;omega),if_neg (by unfold first at *;omega),
        paper,List.getElem?_eq_none (by unfold first at *;omega)]
      simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
