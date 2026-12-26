import Rule30.SuccinctComplexInstall
import Rule30.SuccinctComplexWindows

/-!
A window spanning complete records of the timed physical row
distinguishes the phases of both streams. Any single-word spelling
of that exact row must provide all these different windows.
-/
namespace Rule30.Succinct.Complex.Windows
open Complexity.Packed.Binary
set_option maxHeartbeats 2600000
set_option Elab.async false

def Merges (u v w : Word) :=
  w.expand=List.zipWith (· || ·) (Sheet.sheet true u).expand (Sheet.sheet false v).expand

def shift (s : Bool) := if s then 5 else 4

theorem channel (r : List Record) (i : Nat) (h : i<r.length) (s : Bool) :
    (commands r)[10*i+shift s]?=some (if s then r[i].2 else r[i].1) := by
  induction r generalizing i with
  | nil => contradiction
  | cons p r ih =>
    rw [commands,List.flatMap_cons]
    cases i with
    | zero => cases s <;> rfl
    | succ i =>
      rw [List.getElem?_append_right (by rw [show (fields p.1 p.2).length=10 from rfl];omega),
        show (fields p.1 p.2).length=10 from rfl,
        show 10*(i+1)+shift s-10=10*i+shift s by omega]
      exact ih i (by simpa using h)

theorem physical (u v w : Word) (e : u.width=v.width) (a : Merges u v w) :
    w.width=Sheet.span u.width ∧ ∀i<u.width,∀s : Bool,
    w.bit (w.width-1-(6591+9586*(10*i+shift s)))=(if s then v.bit i else u.bit i) := by
  have b := Sheet.merge (· || ·) (by decide) (by decide) u v e
  let r := u.expand.zip v.expand
  let t := commands r ++ [false]
  have g : w.expand=(Sheet.tape t).reverse := a.trans b
  have l : r.length=u.width := by
    unfold r
    rw [List.length_zip,Word.length,Word.length,←e,Nat.min_self]
  have h : (commands r).length=10*u.width := by rw [total,l]
  have c : (Sheet.tape t).length=w.width := by rw [←Word.length w,g,List.length_reverse]
  have m : w.width=Sheet.span u.width := by
    rw [←c,Sheet.tapeSize,show t=commands r++[false] from rfl,List.length_append,h,
      List.length_singleton,Sheet.span]
    omega
  refine ⟨m,?_⟩
  intro i j s
  let k := 10*i+shift s
  have f : k<(commands r).length := by unfold k shift;split <;> omega
  have a' : k<t.length := by unfold t;rw [List.length_append];omega
  have d : 6591+9586*k<w.width := by rw [←c,Sheet.tapeSize];omega
  have z := Patch.inField t k 6555 a' (by decide)
  rw [if_pos rfl,show 36+9586*k+6555=6591+9586*k by omega] at z
  change w.bit (w.width-1-(6591+9586*k))=_
  rw [Word.bit,Word.exact_lookup,g,List.getElem?_reverse (by omega),c,
    show w.width-1-(w.width-1-(6591+9586*k))=6591+9586*k by omega,
    Sheet.atTape _ _ (by omega),z,←List.getElem?_eq_getElem a',
    show t=commands r++[false] from rfl,List.getElem?_append_left f]
  have y := channel r i (by omega) s
  unfold r at y
  rw [List.getElem_zip] at y
  rw [show k=10*i+shift s from rfl,show r=u.expand.zip v.expand from rfl,y,
    Word.in_range u i j,Word.in_range v i (by omega)]
  rfl

theorem agrees (u v w : Word) (e : u.width=v.width) (a : Merges u v w)
    (i j q : Nat) (l : i+2*q≤u.width) (h : j+2*q≤u.width)
    (starts : Nat → Nat) (z : ∀b,starts b=w.width-36-95860*(b+2*q))
    (same : sample w (191720*q) (starts i)=sample w (191720*q) (starts j))
    (d : Nat) (p : d<2*q) (s : Bool) :
    (if s then v.bit (i+d) else u.bit (i+d))=(if s then v.bit (j+d) else u.bit (j+d)) := by
  obtain ⟨m,r⟩ := physical u v w e a
  unfold Sheet.span at m
  have b : shift s≤5 := by unfold shift;split <;> decide
  let k := 191720*q-6556-95860*d-9586*shift s
  have c := congrFun same (⟨k,by unfold k;omega⟩ : Fin (191720*q))
  change w.bit (starts i+k)=w.bit (starts j+k) at c
  rw [z,z,show w.width-36-95860*(i+2*q)+k=
      w.width-1-(6591+9586*(10*(i+d)+shift s)) by unfold k;omega,
    show w.width-36-95860*(j+2*q)+k=
      w.width-1-(6591+9586*(10*(j+d)+shift s)) by unfold k;omega,
    r _ (by omega),r _ (by omega)] at c
  exact c

end Rule30.Succinct.Complex.Windows
