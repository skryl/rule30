import Rule30.LampStopBorrowToggleWriteFinite

/-!
Every 288-tick instruction ends at a canonical interface. The *whole*
western half-line then agrees with a fresh installation of the untouched
suffix, initialized with the bit actually produced at site −19.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Finite
open Closed (strip)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {x : Row} {u v : List Op} {s : Bool}

theorem drop (u v : List Op) (n : Nat) :
    script (u ++ v) (u.length+n)=script v n := by
  simp [script,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem later (u v : List Op) (n : Nat) :
    source (u ++ v) (3*u.length+n)=source v n := by
  rw [source,source,compile,compile,show (3*u.length+n)/3=u.length+n/3 by omega,
    show (3*u.length+n)%3=n%3 by omega,drop]

theorem below (u v : List Op) (n m : Nat) :
    strip (deck (source (u ++ v))) (12*u.length+n) m=
      strip (deck (source v)) n m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [strip,strip,show 12*u.length+n+1=12*u.length+(n+1) by omega,ih]
    congr 1
    rw [deck,deck,
      show (12*u.length+n)/4=3*u.length+n/4 by omega,
      show phase (12*u.length+n)=phase n by apply Fin.ext;unfold phase;dsimp;omega,
      later]

theorem normal (g : Script) (s : Bool) (n : Nat) :
    record (compile g) s (12*n)=initial (state g s n) := by
  rw [←computes]
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 12*(n+1)=4*(3*n+2)+(3:Fin 4).val+1 by change 12*(n+1)=4*(3*n+2)+3+1;omega,segment,
      show 3*(n+1)=3*n+2+1 by omega,show value (compile g) s (3*n+2+1)=
        (compile g (3*n+2)).apply (value (compile g) s (3*n+2)) from rfl,(chunk g n).2.2]
    cases value (compile g) s (3*n+2) <;> rfl

theorem suffix (h : Fits x (install (u ++ v) s)) :
    Fits (run x (288*u.length)) (install v (run x (288*u.length) (-19))) := by
  rw [raw h u.length (by simp),show 288*u.length=24*(12*u.length) by omega]
  have z := reaches h (12*u.length) (by simp;omega)
  rw [show 12*(u ++ v).length-12*u.length=12*v.length by simp;omega,
    show strip (deck (source (u ++ v))) (12*u.length) (12*v.length)=
      strip (deck (source v)) 0 (12*v.length) from below u v 0 _,
    show record (source (u ++ v)) s (12*u.length)=initial (state (script (u ++ v)) s u.length)
      from normal _ _ _] at z
  exact z

theorem one (h : Fits x (install (o :: v) s)) :
    Fits (run x 288) (install v (o.apply s)) := by
  have z := suffix (u:=[o]) (v:=v) h
  change Fits (run x 288) (install v (run x (288*(0+1)) (-19))) at z
  rw [apply h 0 (by simp),raw h 0 (by omega)] at z
  exact z

end Rule30.LampStop.Borrow.Toggle.Write.Finite
