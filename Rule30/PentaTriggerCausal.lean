import Rule30.PentaTriggerInput

namespace Rule30.Penta.Trigger
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
set_option Elab.async false
variable {P u v w a b i j : Tape} {q : Bool} {k n : Nat}

open HiddenTile.Ivy.Fifo (config)

def event (P : Tape) (d : Digit) (r : Bool) (tail : Word) : CTS.Config (Binary.source P) :=
  ⟨d,r::tail⟩

theorem produced (P u v : Tape) (q : Bool) (k n : Nat) (a : n≤k) :
    ∃tail,config (Binary.source P) (input q u v k) (date P u v q k (n+1))=
      event P (destination (k-n)) q tail := by
  obtain ⟨r,e⟩ := written P u v q k n a
  have l := HiddenTile.Ivy.Fifo.phase (p:=Binary.source P) (w:=input q u v k)
    (k:=date P u v q k (n+1)) (by rw [e];simp)
  change _=phase (date P u v q k (n+1)) at l
  rw [aligned _ _ _ _ _ _ a] at l
  unfold line at e
  refine ⟨r,?_⟩
  generalize config (Binary.source P) (input q u v k) (date P u v q k (n+1))=z at *
  cases z
  simp_all only [event]

theorem realign (P : Tape) (r : Bool) (k : Nat) (tail : Word) :
    Halts CTS.next CTS.halted (event P (destination k) r tail) ↔
      ∃t,line (Binary.source P) (restart (destination k) r tail) t=[] := by
  cases k with
  | succ => rfl
  | zero =>
    constructor
    · rintro ⟨t,h⟩
      exact ⟨t+1,h⟩
    rintro ⟨t,h⟩
    cases t with
    | zero => contradiction
    | succ t => exact ⟨t,h⟩

end Rule30.Penta.Trigger
