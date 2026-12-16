import Rule30.DoubleRelayBobbinTrackPulseSlot
import Rule30.DoubleRelayBobbinCrossCancel

/-! A single 16-phase table. Its odd phases build two unary banks.
Its even phases simulate the growing eight-phase cancellation table. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

abbrev base := Cross.program Cross.cancel

def double (w : Word) : Word := w.flatMap fun b => [b,false]
def zero (n : Nat) : Word := List.replicate n false
def mark (n : Nat) : Word := zero n ++ true :: zero (15-n)

def odd : Nat → Word
  | 1 => zero 2
  | 3 => mark 9
  | 5 => zero 2
  | 7 => zero 14
  | 9 => []
  | 11 => double Cross.X
  | 13 => mark 15
  | _ => double (Cross.X ++ Cross.Y)

def program : CTS.Program where
  size := 16
  positive := by decide
  rules i := if i.val%2=0 then double (base.rules ⟨i.val/2,by
    have := i.isLt
    change i.val/2<8
    omega⟩) else odd i.val

def slot (i : Fin base.size) : Fin program.size := ⟨2*i.val,by
  have h : i.val<8 := i.isLt
  change 2*i.val<16
  omega⟩

def lift (s : CTS.Config base) : CTS.Config program := ⟨slot s.phase,double s.tape⟩

theorem even (i : Fin base.size) :
    program.rules (slot i)=double (base.rules i) := by
  exact (by decide +kernel : ∀j : Fin 8,program.rules (slot j)=double (base.rules j)) i

theorem doubled (i : Fin base.size) :
    ((↑(slot i)+1)%16+1)%16=2*((i.val+1)%8) := by
  change ((2*i.val+1)%16+1)%16=_
  omega

theorem advance (s : CTS.Config base) :
    iterateSource CTS.next (lift s) 2=lift (CTS.next s) := by
  rcases s with ⟨i,_|⟨b,w⟩⟩
  · rfl
  change CTS.next (CTS.next (⟨slot i,b::false::double w⟩ : CTS.Config program))=_
  cases b
  · simp only [CTS.next,Bool.false_eq_true,if_false,lift]
    congr 1
    exact Fin.ext (doubled i)
  simp only [CTS.next,if_true,List.cons_append,Bool.false_eq_true,if_false,even,lift,double,
    List.flatMap_append]
  congr 1
  exact Fin.ext (doubled i)

theorem steps (s : CTS.Config base) (n : Nat) :
    iterateSource CTS.next (lift s) (2*n)=lift (iterateSource CTS.next s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,Code.plus,advance,iterateSource,ih]

theorem complete (s : CTS.Config base) : CTS.halted (lift s) ↔ CTS.halted s := by
  rcases s with ⟨i,w⟩
  cases w
  · exact iff_of_true rfl rfl
  exact iff_of_false (by intro h; cases h) (by intro h; cases h)

theorem later {p : CTS.Program} {x : CTS.Config p} (g : CTS.halted x) (k : Nat) :
    CTS.halted (iterateSource CTS.next x k) := by
  have e : CTS.next x=x := by unfold CTS.halted at g; rw [CTS.next,g]
  induction k with
  | zero => exact g
  | succ k ih => rw [iterateSource,e]; exact ih

theorem simulated (s : CTS.Config base) :
    Halts CTS.next CTS.halted (lift s) ↔ Halts CTS.next CTS.halted s := by
  constructor
  · rintro ⟨k,g⟩
    have e := later g k
    rw [←Code.plus,←Nat.two_mul,steps,complete] at e
    exact ⟨k,e⟩
  rintro ⟨k,g⟩
  exact ⟨2*k,by rw [steps,complete]; exact g⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
