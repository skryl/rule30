import Rule30.CenterMasks
import Rule30.Locality

/-! The eight-tick version of the ternary pulse. Its pure extension
has spatial period eighty, with the phase advancing by ten per tick. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def pattern : Nat := 0xa29bac460f013fd922db
def bit (i : Int) := pattern.testBit (i%80).toNat
def clock (a : Int) (t : Nat) : Row := fun i => bit (i-a+10*↑t)

def Ready (x : Row) (a : Int) := ∀i≤a+2,x i=bit (i-a)
def Low (x : Row) (a : Int) (k : Nat) := run x (8*k) (a+3)=false
def Pair (x : Row) (i : Int) (t : Nat) :=
  0<t ∧ run x (t-1) i=false ∧ run x t i=false
def FirstLow (x : Row) (a : Int) (k : Nat) := Low x a k ∧ ∀j<k,¬Low x a j
def FirstPair (x : Row) (i : Int) (t : Nat) := Pair x i t ∧ ∀j<t,¬Pair x i j

theorem same (h : i%80=p%80) : bit i=bit p := by rw [bit,bit,h]

theorem tick (i : Int) :
    localRule (bit (i-1)) (bit i) (bit (i+1))=bit (i+10) := by
  have table : ∀j : Fin 80,localRule (bit (j.val-1)) (bit j.val)
    (bit (j.val+1))=bit (j.val+10) := by decide +kernel
  let j : Fin 80 := ⟨(i%80).toNat,by omega⟩
  have h : (j.val:Int)=i%80 := by unfold j;simp;omega
  rw [same (i:=i-1) (p:=j.val-1) (by omega),same (i:=i) (p:=j.val) (by omega),
    same (i:=i+1) (p:=j.val+1) (by omega),same (i:=i+10) (p:=j.val+10) (by omega)]
  exact table j

theorem next (a : Int) (t : Nat) : step (clock a t)=clock a (t+1) := by
  funext i
  simp only [step,clock]
  rw [show i-1-a+10*↑t=i-a+10*↑t-1 by omega,
    show i+1-a+10*↑t=i-a+10*↑t+1 by omega,tick]
  congr 1;omega

theorem orbit (a : Int) (t : Nat) : run (clock a 0) t=clock a t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,next]

theorem period (a : Int) (t : Nat) : clock a (t+8)=clock a t := by
  funext i
  exact same (by omega)

theorem pure (a : Int) : Ready (clock a 0) a := by
  intro i _
  simp [clock]

theorem highs (a : Int) (k : Nat) : run (clock a 0) (8*k) (a+3)=true := by
  rw [orbit,clock,same (p:=3) (by omega)]
  rfl

theorem noAdjacent (t : Nat) : bit (-1+10*(t:Int))=true ∨ bit (-1+10*((t:Int)+1))=true := by
  have q : ∀j : Fin 8,bit (-1+10*(j.val:Int))=true ∨
      bit (-1+10*((j.val:Int)+1))=true := by decide +kernel
  let j : Fin 8 := ⟨t%8,by omega⟩
  have l : j.val=t%8 := rfl
  rw [same (i:=-1+10*(t:Int)) (p:=-1+10*(j.val:Int)) (by omega),
    same (i:=-1+10*((t:Int)+1)) (p:=-1+10*((j.val:Int)+1)) (by omega)]
  exact q j

theorem silent (a : Int) (t : Nat) : ¬Pair (clock a 0) (a-1) t := by
  rintro ⟨l,d,e⟩
  rw [orbit,clock,show a-1-a=(-1:Int) by omega] at d e
  rw [show (t:Int)=↑(t-1:Nat)+1 by omega] at e
  rcases noAdjacent (t-1) with u|u
  · rw [u] at d;contradiction
  rw [u] at e;contradiction

end Rule30.Coupler.Beat
