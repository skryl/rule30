import Rule30.BobbinRelayRailTwentyThreeSwitchDecide

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
open Switch
open Transit.Panel (Matches)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
A single operand pin on site −5 of a fixed array. Its neighboring
output at site t−6 ignores the operand on every 46-tick boundary
of the intact array. A long finite gap in the eastern clock lets
the operand through on a later boundary.
-/

def constant (b : Bool) : Data := fun _ => b

def raw (k r : Nat) (b : Bool) : Row := fun j =>
  if j= -5 then b else gap k (constant false) r j

def value (k r : Nat) (b : Bool) (t : Nat) := frame (raw k r b) t (-6)

def sensitive (k r j : Nat) := value k r false (46*j) ^^ value k r true (46*j)

theorem one (x : Row) (t : Nat) (p : Int) :
    frame x (t+1) p=localRule (frame x t p) (frame x t (p+1)) (frame x t (p+2)) := by
  simp only [frame,run,Rule30.step]
  rw [show p+↑(t+1:Nat)-1=p+↑t by omega,show p+↑(t+1:Nat)+1=p+2+↑t by omega,
    show p+↑(t+1:Nat)=p+1+↑t by omega]

theorem persist {x y : Row} {p : Int} {b : Bool} (h : Matches x y p)
    (e : x p=(y p ^^ b)) (t : Nat) : frame x t p=(frame y t p ^^ b) := by
  induction t with
  | zero => simpa only [Ruler.origin] using e
  | succ t ih =>
    rw [one,one,ih,h.time t (p+1) (by omega),h.time t (p+2) (by omega)]
    exact (by decide : ∀ a c d f : Bool,localRule (a ^^ f) c d=(localRule a c d ^^ f)) _ _ _ _

theorem operand (k r t : Nat) (b : Bool) :
    frame (raw k r b) t (-5)=(frame (raw k r false) t (-5) ^^ b) := by
  apply persist
  · intro j h;rw [raw,raw,if_neg (by omega),if_neg (by omega)]
  simp [raw]

theorem reference (k r : Nat) (b : Bool) (t : Nat) :
    value k r b t=(frame (gap k (constant b) r) t (-6) ^^ b) := by
  apply persist
  · intro j h
    by_cases e : j= -5
    · rw [e,raw,if_pos rfl,gap,if_neg (by omega),board,if_neg (by omega)]
      exact (pin b).symm
    rw [raw,if_neg e,gap,gap]
    split
    · rfl
    by_cases u : 0≤j
    · rw [board,board,if_pos u,if_pos u]
    have m : j= -4 ∨ j= -3 ∨ j= -2 ∨ j= -1 := by omega
    rcases m with l|l|l|l <;> rw [l] <;> cases b <;> decide +kernel
  rw [raw,if_neg (by decide),gap,gap,if_neg (by omega),if_neg (by omega)]
  cases b <;> decide +kernel

theorem normal (b : Bool) (j : Nat) :
    (frame (board 0 (constant b)) (46*j) (-6) ^^ b)=true := by
  rw [frame,show 46*j=23*(2*j) by omega,orbit,board,if_neg (by omega)]
  dsimp only [constant]
  rw [show ((0:Int)+↑(23*(2*j):Nat)-1-(-6+↑(23*(2*j):Nat))).toNat=5 by omega]
  have z : phase b (2*j)=b := by simp [phase,show (2*j)%2=0 by omega]
  rw [z]
  cases b <;> decide +kernel

theorem quiet (k r j : Nat) (b : Bool) (l : 2*j≤k) :
    value k r b (46*j)=true := by
  rw [reference,Switch.safe k _ _ _ (by omega) _ (by decide),normal]

theorem intact (k j : Nat) (b : Bool) : value k 0 b (46*j)=true := by
  rw [reference,empty,normal]

def far (k : Nat) := 2*(46*jump (23*k+5))+1

theorem copied (k : Nat) (b : Bool) :
    value k (far k) b (46*jump (23*k+5))=b := by
  have e : frame (clip k (constant b)) 2 (-6)=false := by
    have u : frame (clip k (constant b)) 2 (-6)=frame (board 0 (constant b)) 2 (-6) := by
      apply light_cone
      intro i _ h
      rw [clip,if_pos (by omega)]
    rw [u];cases b <;> decide +kernel
  rw [reference,bridge (by unfold far;omega) k _ _ (by decide),
    show 46*jump (23*k+5)=0+23*(2*jump (23*k+5)) by omega,
    later (k:=23*k+5) (clipped k _) (by omega),e,Bool.false_xor]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
