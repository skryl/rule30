import Rule30.FlareMountPad

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

def board (p q : Program) (w : Word) : Row := fun i =>
  if i<startAt p q w.length then row q (pad p q w) i
  else ((raw p)[(i-startAt p q w.length).toNat]?).getD false

variable (p q : Program) (w : Word)

theorem lower (i : Int) (h : i<startAt p q w.length) :
    board p q w i=row q (pad p q w) i := if_pos h

theorem upper (i : Int) (h : startAt p q w.length+↑(raw p).length≤i) :
    board p q w i=false := by
  rw [board,if_neg (by omega),List.getElem?_eq_none (by omega)];rfl

theorem westSide : Base (board p q w) 9 47 := by
  intro i h
  have b := before p q w.length
  rw [lower _ _ _ _ (by omega),off (by intro j u;have := between q u;omega),
    field,if_pos (by unfold last Mill.point Mill.base;omega),Intercept.board,
    if_neg (by unfold Mill.point Mill.base;omega),Mill.Socket.bare]
  exact same (by omega)

theorem sameTop : ∀ i≥startAt p q w.length,
    frame (board p q w) (period p) i=board p q w i := by
  intro i h
  have z := RayPeriod.blank (upper p q w) (half p) ((half p).log2+1)
    Nat.lt_log2_self 0 i (by unfold half;omega)
  rw [Nat.zero_add,Ruler.origin] at z
  exact z

def clock : Clock where
  x := board p q w
  d := startAt p q w.length
  P := period p
  E := Binary.age 0 w
  H := sameTop p q w
  B j := (startAt p q w.length-inspect 9 (2^(power p+j))).toNat
  L j := by
    have := interior 9 (2^(power p+j))
    have := before p q w.length
    rw [period,←Nat.pow_add,show startAt p q w.length-
        ↑(startAt p q w.length-inspect 9 (2^(power p+j))).toNat=
          inspect 9 (2^(power p+j)) by omega]
    exact (westSide p q w).changed _

theorem loaded : Binary.Loaded (clock p q w) p := by
  unfold Binary.Loaded Binary.table
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h g
  rw [List.getElem_ofFn]
  change board p q w (startAt p q w.length+↑i)=_
  rw [board,if_neg (by omega),show (startAt p q w.length+↑i-startAt p q w.length).toNat=i by omega,
    List.getElem?_eq_getElem g]
  rfl

theorem data (i : Nat) (h : i<w.length) :
    board p q w (pin q (pad p q w).length i)=digit w i := by
  have z : i<(pad p q w).length := by rw [extended];omega
  rw [lower _ _ _ _ (by rw [current];have := between q z;omega),literal q z,
    digit,pad,List.getElem?_append_left h]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
