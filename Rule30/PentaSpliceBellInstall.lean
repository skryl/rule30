import Rule30.PentaSpliceBellCausal
import Rule30.PentaSpliceTape

/-! The whole original 92n-cell program and register survive
unchanged on the mounted row. The western extension can depend
on the program, but is built independently of the accumulator. -/
namespace Rule30.Penta.Splice.Bell
open Rule30.Two.Feedback.Five (Held packet)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false
variable {x y : Row} {a : Int} {k n : Nat} {d : Bool} {u v : Program}

theorem patch (u : Program) (x y : Row) :
    Routing.Op.Pins (load u x) (92*u.length) (load u y) := by
  induction u with
  | nil =>
    intro i e l
    simp at e;omega
  | cons z u ih =>
    obtain ⟨p,b⟩ := z
    rw [List.length_cons,show 92*(u.length+1)=92+92*u.length by omega,load,load]
    exact shield ih p b

theorem copy (u : Program) (d : Bool) (i : Int) (l : -92*↑u.length≤i) :
    row u d (i+base u.length)=seed u d i := by
  simp only [row,install,Int.add_sub_cancel]
  by_cases q : i<0
  · rw [if_pos q,seed,if_neg (by omega),infinite,if_pos q]
    exact patch u _ _ i (by omega) q
  rw [if_neg q]
  by_cases e : i<8
  · rw [if_pos e,seed,if_neg (by omega),infinite,if_neg q]
  rw [if_neg e,Splice.finite _ _ _ (Or.inr (by omega))]

theorem intact (u : Program) (d : Bool) (t : Nat) (i : Int)
    (l : -92*↑u.length≤i-↑t) :
    run (row u d) t (i+base u.length)=run (seed u d) t i := by
  rw [←translate]
  exact light_cone (fun j g _ => copy u d j (by omega))

theorem trace (u v : Program) (p b d : Bool) :
    let w := u++(p,b)::v
    let x := row w d
    let i := center w.length u.length
    let t := 65*u.length
    let s := stateAt u d
    run x t (i-1)=b ∧ run x t (i+7)=s ∧
    run x (t+13) (i-17)=p ∧ run x (t+13) (i-4)=(b || s) ∧
    run x (t+65) (i-20)=op p b s := by
  let w := u++(p,b)::v
  have h := generated (x:=row w d) (u:=u) (v:=v) (p:=p) (b:=b) (d:=d)
    off (ready w d _)
  dsimp only at h ⊢
  rw [quiet,ordinary,off,Bool.xor_false,Bool.xor_false,
    show 65*(u.length+1)=65*u.length+65 by omega,
    show center (u++(p,b)::v).length (u.length+1)+7=
      center (u++(p,b)::v).length u.length-20 by unfold center;omega] at h
  exact h

theorem stationary (u : Program) (d : Bool) (t : Nat) :
    Column.Heartbeat.breaks (row u d) t ↔ stateAt u d=true ∧ due u.length=t := by
  have e := send (x:=row u d) (u:=u) (d:=d) (ready u d _)
  have q := (Pin.ready _).ready e.1
  constructor
  · intro l
    have g := (Column.Heartbeat.first_miss q).mp l
    have z := (autonomous u d).1.mp ((Column.equivalence q).mpr g.rings)
    exact ⟨z,by
      have h := (Pin.trigger (Pin.ready _) e.1 (e.2.trans z)).unique g
      unfold due Pin.due port at *
      omega⟩
  rintro ⟨z,rfl⟩
  exact (Pin.arrival (Pin.ready _) e.1 (e.2.trans z)).2

end Rule30.Penta.Splice.Bell
