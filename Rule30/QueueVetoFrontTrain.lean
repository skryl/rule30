import Rule30.QueueVetoFrontGate

/-! Each label bit supplies a physical input. After the train,
the first high has position zero or two in moving coordinates,
depending on the accumulated parity. -/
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

def edge (n : Nat) : Int := 16*↑(n+1)
def crown (n : Nat) := edge n+1
def ready (n : Nat) := 9*n+10
def last (n : Nat) := edge n-7*↑n

variable (w : Word) (b : Bool)

def layout := Duet.prepare (edge w.length) w (gate (last w.length))
def train : Row := fun i =>
  if i<edge w.length then layout w i else
  if i=edge w.length then !b else decide (i=crown w.length)
def pulse := frame (train w b) (ready w.length)

theorem header : Top (train w b) (crown w.length) 1 := by
  intro i
  rw [train,if_neg (by unfold crown;omega),if_neg (by unfold crown;omega)]
  cases i with
  | zero => simp
  | succ i =>
    rw [decide_eq_false (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem input : Duet.Entry (train w b) (edge w.length) (layout w) (!b) := by
  refine ⟨fun i h => by rw [train,if_pos (by omega)],?_,by simp [train]⟩
  rw [train,if_pos (by omega)]
  exact Duet.prepare.reserve _ _ _ (Duet.low _ _ _)

theorem lastGate :
    Duet.Entry (run (train w b) (9*w.length)) (last w.length)
      (gate (last w.length)) (Duet.fold w (!b)) :=
  Duet.Entry.through (input w b) (Duet.low _ _ _)

theorem folded : Duet.fold w b=bit w b := by
  induction w generalizing b with
  | nil => simp [Duet.fold,bit,odd,total]
  | cons a w ih =>
    rw [Duet.fold,ih,bit,bit,total]
    by_cases h : total w%2=1 <;> cases a <;> cases b <;>
      simp [odd,Bool.toNat,h] <;> omega

theorem release :
    (∀ i<0, pulse w b i=false) ∧ pulse w b 0=bit w b ∧
    pulse w b 1=false ∧ pulse w b 2= !bit w b := by
  have s := drop (lastGate w b)
  have g : last w.length-16=↑(9*w.length:Nat) := by unfold last edge;omega
  rw [folded,Parity.inverse,Bool.not_not,g] at s
  have r (i : Int) :
      pulse w b i=frame (run (train w b) (9*w.length)) 10 (↑(9*w.length:Nat)+i) := by
    rw [pulse,ready,frame,frame,run_add]
    congr 1
    omega
  simp only [r,Int.add_zero]
  exact ⟨fun i h => s.1 _ (by omega),s.2⟩

def First (x : Row) (s : Int) := (∀ i<s, x i=false) ∧ x s=true
def lead (z : Bool) : Int := if z then 0 else 2

theorem initial : First (pulse w b) (lead (bit w b)) := by
  have h := release w b
  cases g : bit w b
  · rw [g] at h
    refine ⟨?_,h.2.2.2⟩
    intro i l
    change i<2 at l
    rcases (show i<0 ∨ i=0 ∨ i=1 by omega) with z|rfl|rfl
    · exact h.1 i z
    · exact h.2.1
    exact h.2.2.1
  exact ⟨h.1,h.2.1.trans g⟩

theorem advance {x : Row} {s : Int} (h : First x s) (t : Nat) :
    First (frame x t) (s-2*↑t) ∧ (0<t → frame x t (s-2*↑t+1)=true) := by
  induction t with
  | zero => simp [Ruler.origin,h]
  | succ t ih =>
    have e : s-2*↑(t+1:Nat)=s-2*↑t-2 := by omega
    rw [e]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i l
      rw [HiddenTile.advance,ih.1.1 _ (by omega),ih.1.1 _ (by omega),ih.1.1 _ (by omega)]
      rfl
    · rw [HiddenTile.advance,ih.1.1 _ (by omega),ih.1.1 _ (by omega),
        show s-2*↑t-2+2=s-2*↑t by omega,ih.1.2]
      rfl
    intro _
    rw [HiddenTile.advance,ih.1.1 _ (by omega),show s-2*↑t-2+1+1=s-2*↑t by omega,ih.1.2]
    rfl

def reach (r : Int) := (1-r).toNat/2

theorem carried (r : Int) (l : r<0) :
    frame (pulse w b) (reach r) r=bit w b := by
  have s := advance (initial w b) (reach r)
  cases g : bit w b <;> rw [g] at s
  · exact s.1.1 _ (by unfold lead reach;simp;omega)
  rcases (show r=lead true-2*↑(reach r) ∨ r=lead true-2*↑(reach r)+1 by
    unfold lead reach;simp;omega) with e|e
  · exact (congrArg (frame (pulse w b) (reach r)) e).trans s.1.2
  exact (congrArg (frame (pulse w b) (reach r)) e).trans (s.2 (by unfold reach;omega))

end Rule30.QueueVeto.Frontier
