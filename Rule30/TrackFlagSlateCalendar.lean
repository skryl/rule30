import Rule30.TrackFlagSlateMessages

/-! One query date per epoch, using only the period and the
raw first row of the candidate rectangle. The phase calculation
contains no command or appendant operation. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Glide (P pos)
open Queue (panel body)
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000

abbrev valid (p : CTS.Program) (e : Nat) := Slate.enabled (P p) e
def phase (q e : Nat) := if Slate.enabled q e then 3*cycle e-(Slate.ask e+1) else 3*cycle e
def date (p : CTS.Program) (e : Nat) := P p*phase (P p) e
def finish (p : CTS.Program) (e : Nat) := date p e+duration e
def index (p : CTS.Program) (w : Word) (e : Nat) := body w+1+phase (P p) e
def wins (w : Word) (e : Nat) := Slate.ask e=body w

variable {p : CTS.Program} {e t : Nat} {w : Word}

theorem short (g : valid p e) : Slate.ask e<cycle e := by
  have a := Slate.enough g
  have b := Slate.low e
  rw [Slate.power] at b
  exact Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega : 3*Slate.side e≤exponent e))

theorem period (p : CTS.Program) (e : Nat) :
    2*edge p e≤date p e ∧ date p e≤4*edge p e := by
  have a : 2*cycle e≤phase (P p) e ∧ phase (P p) e≤4*cycle e := by
    unfold phase
    split
    · rename_i g;have := short (p:=p) g;omega
    omega
  have g := Nat.mul_le_mul_left (P p) a.1
  have h := Nat.mul_le_mul_left (P p) a.2
  rw [Nat.mul_left_comm] at g
  rw [Nat.mul_left_comm (P p) 4] at h
  exact ⟨g,h⟩

theorem window (p : CTS.Program) (e : Nat) :
    edge p e+10<date p e ∧ finish p e+16<edge p (e+1) := by
  have g := period p e
  have a := spacious p e
  rw [growth,finish,duration]
  omega

theorem inside (h : date p e≤t+8) (u : t≤finish p e+15) : epoch p t=e := by
  have a := window p e
  exact (within p e t).mpr ⟨.inr (by omega),by omega⟩

theorem age (p : CTS.Program) (e : Nat) : 10<date p e := by
  have := window p e
  omega

theorem snapshot (p : CTS.Program) (w : Word) (e : Nat) :
    frame ((Queue.code p).row w) (date p e)=(panel p).stream (index p w e) := by
  rw [Queue.encoded,Queue.install,Queue.Panel.deck]
  change (panel p).after ((panel p).stream (Queue.launch 0 w)) _=_
  rw [(panel p).clock,Queue.formula,Nat.pow_zero,Nat.one_mul]
  rfl

theorem marker (p : CTS.Program) (w : Word) (e : Nat) :
    frame ((Queue.code p).row w) (date p e) (ray e+2*↑(duration e))=true := by
  rw [snapshot,show ray e+2*↑(duration e)=(panel p).source by
    have f : (panel p).source=(-2:Int) := rfl
    unfold ray depth
    omega]
  exact (((panel p).blank 0 _).mp (((panel p).reset _ 0).mpr (by simp))).1

theorem equation (g : valid p e) (w : Word) :
    index p w e+Slate.ask e=3*cycle e+body w := by
  have f := short g
  rw [index,phase,if_pos g]
  omega

theorem winning (g : valid p e) (h : wins w e) : index p w e=3*cycle e := by
  have f := equation g w
  unfold wins at h
  omega

end Rule30.TrackFlag.Walk.Feed
