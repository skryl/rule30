import Rule30.FlareMountClock

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

def code (p q : Program) : Encoding where
  left := Intercept.left
  right := ⟨[false],by decide⟩
  start _ := 21
  data w := List.ofFn fun i : Fin (startAt p q w.length+↑(raw p).length-21).toNat =>
    board p q w (21+↑i.val)

variable (p q : Program) (w : Word)

theorem encoded : (code p q).row w=board p q w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    have := before p q w.length
    rw [lower _ _ _ _ (by omega),←Forest.encoded,Encoding.row]
    simp only [Forest.code,if_pos h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show 21+↑(i-21).toNat=i by omega]
  rename_i r
  rw [List.length_ofFn] at r
  rw [upper _ _ _ _ (by omega)]
  simp [Period.read]

/-- The pin readings also recover the input-dependent initial
age of the moving parser. -/
def inspectWord (p q : Program) (n : Nat) (x : Row) :=
  List.ofFn fun i : Fin n => x (pin q (n+space p q n) i.val)

theorem initialWord :
    inspectWord p q w.length ((code p q).row w)=w := by
  rw [encoded,inspectWord]
  apply List.ext_getElem
  · simp
  intro i h g
  rw [List.getElem_ofFn]
  have z := data p q w i g
  rw [extended,digit,List.getElem?_eq_getElem g] at z
  exact z

theorem firstAge :
    (clock p q w).E=Binary.age 0 (inspectWord p q w.length ((code p q).row w)) := by
  rw [initialWord];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
