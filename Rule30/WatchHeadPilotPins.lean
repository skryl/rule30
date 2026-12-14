import Rule30.WatchHeadPilotEncode

/-!
Thirteen individual outputs of the clock. At the strobe exactly
one has both of its two control bits blank and consequently holds.
Every other output is complemented. Each detector needs one ray
at two successive ticks, or just its adjacent pair at launch.
-/
namespace Rule30.HeadPilot
open Ruler (frame)
open Packet (evolve)

def pin : Nat → Nat
  | 0 => 44
  | 1 => 23
  | 2 => 11
  | 3 => 66
  | 4 => 45
  | 5 => 33
  | 6 => 12
  | 7 => 67
  | 8 => 55
  | 9 => 34
  | 10 => 22
  | 11 => 16
  | _ => 56

def quiet (x : Row) (i : Nat) := !(x (↑(pin i+1:Nat)) || x (↑(pin i+2:Nat)))

def held (x : Row) (i : Nat) := x (↑(pin i)) == frame x 1 (↑(pin i))

theorem gate (x : Row) (i : Nat) :
    frame x 1 (↑(pin i))=(x (↑(pin i)) ^^ !quiet x i) := by
  rw [show 1=0+1 by decide,tick,Ruler.origin,quiet]
  simp [localRule,Int.natCast_add]

theorem equivalent (x : Row) (i : Nat) : held x i=quiet x i := by
  rw [held,gate]
  exact (show ∀ a b : Bool,(a == (a ^^ !b))=b by decide) _ _

theorem selected (s i : Nat) (a : i<13) :
    quiet (live s) i=decide (s%13=i) := by
  have u : ∀ k : Fin 13,pin k.val≤67 := by decide +kernel
  have h : pin i≤67 := u ⟨i,a⟩
  have g : ∀ j k : Fin 13,
      let z := evolve word ((32*j.val+1)%26)
      (!(z.testBit (pin k.val+1) || z.testBit (pin k.val+2)))=decide (j.val=k.val) := by
    decide +kernel
  have f := g ⟨s%13,by omega⟩ ⟨i,a⟩
  simp only [show (32*(s%13)+1)%26=(32*s+1)%26 by omega] at f
  rw [quiet,live,upper _ _ (by omega),upper _ _ (by omega)]
  exact f

theorem one (s i : Nat) (a : i<13) : held (live s) i=decide (s%13=i) := by
  rw [equivalent,selected _ _ a]

theorem pinRule (s i : Nat) (a : i<13) :
    frame (live s) 1 (↑(pin i))=
      if s%13=i then live s (↑(pin i)) else !live s (↑(pin i)) := by
  rw [gate,selected _ _ a]
  split <;> simp_all

theorem unique (s : Nat) :
    held (live s) (s%13)=true ∧ ∀ i,i<13 → held (live s) i=true → i=s%13 := by
  constructor
  · rw [one _ _ (by omega),decide_eq_true rfl]
  intro i a g
  rw [one _ _ a,decide_eq_true_iff] at g
  exact g.symm

end Rule30.HeadPilot
