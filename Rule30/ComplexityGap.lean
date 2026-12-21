import Rule30.Commands

/-! Two low columns eight positions apart admit a stream of pulses
with gaps of either two or three ticks. The cell just beyond the
second low column integrates those pulses on the same orbit. -/
namespace Rule30.Complexity.Gap
open Carrier
set_option maxHeartbeats 3800000
set_option Elab.async false

abbrev Stream := Nat → Bool
def ok (a b c : Bool) := (a || b || c) && !(a && b) && !(b && c)
def Legal (s : Stream) := ∀t,ok (s t) (s (t+1)) (s (t+2))=true
def control (a b c d : Bool) := (a ^^ c) ^^ (b ^^ d)

def part (a b c d e u : Bool) : Nat → Bool
  | 0 => control b c d e
  | 1 => false
  | 2 => !(b ^^ d)
  | 3 => true
  | 4 => a ^^ c
  | 5 => a
  | 6 => a ^^ b
  | 7 => a
  | 8 => a
  | 9 => false
  | _ => u

def view (s : Stream) (t : Nat) :=
  part (s t) (s (t+1)) (s (t+2)) (s (t+3)) (s (t+4))

theorem law (a b c d e f u : Bool) (g : ok a b c=true) (j : Fin 9) :
    let r := part a b c d e u
    localRule (r j.val) (r (j.val+1)) (r (j.val+2)) =
      part b c d e f (u ^^ a) (j.val+2) := by
  decide +revert +kernel

def Section (x : Row) (s : Stream) (t : Nat) (u : Bool) :=
  ∀i : Nat,i≤10 → ray x t (↑i-1)=view s t u i

def Guard (x : Row) (s : Stream) (t : Nat) :=
  ray x t (-1)=control (s (t+1)) (s (t+2)) (s (t+3)) (s (t+4)) ∧ ray x t 0=false

variable {x : Row} {s : Stream} {t : Nat} {u : Bool}

theorem Section.step (h : Section x s t u) (g : Legal s) (l : Guard x s (t+1)) :
    Section x s (t+1) (u ^^ s t) := by
  intro i b
  match i with
  | 0 => exact l.1
  | 1 => exact l.2
  | i+2 =>
    rw [advance,
      show (↑(i+2:Nat):Int)-1-2=↑i-1 by omega,
      show (↑(i+2:Nat):Int)-1-1=↑(i+1:Nat)-1 by omega,
      h i (by omega),h (i+1) (by omega),h (i+2) b]
    exact law _ _ _ _ _ _ _ (g t) ⟨i,by omega⟩

def total (s : Stream) (u : Bool) : Nat → Bool
  | 0 => u
  | j+1 => total s u j ^^ s j

theorem states (b : Section x s 0 u) (g : Legal s) (l : ∀i,i≤t → Guard x s i) :
    Section x s t (total s u t) := by
  induction t with
  | zero => exact b
  | succ t ih => exact (ih (fun i h => l i (by omega))).step g (l _ (by omega))

theorem read (b : Section x s 0 u) (g : Legal s) (l : ∀i,i≤t → Guard x s i) :
    ray x t 4=s t ∧ ray x t 6=s t ∧ ray x t 7=s t ∧ ray x t 8=false ∧
    ray x t 9=total s u t ∧ ray x (t+1) 9=(total s u t ^^ s t) := by
  have z := states b g l
  have p : ray x t 7=s t := z 8 (by decide)
  have q : ray x t 8=false := z 9 (by decide)
  have r : ray x t 9=total s u t := z 10 (by decide)
  refine ⟨z 5 (by decide),z 7 (by decide),p,q,r,?_⟩
  rw [advance,show (9:Int)-2=7 by decide,show (9:Int)-1=8 by decide,p,q,r]
  simp [localRule,Bool.xor_comm]

end Rule30.Complexity.Gap
