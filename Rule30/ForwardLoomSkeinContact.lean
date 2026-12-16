import Rule30.ForwardLoomSkeinAlarm

/-! Four edit sites in a return cycle. The first three address the
three inputs of a 111 gate. The fourth replaces the active stream
by the zero stream. All edits clear one high at the same site. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly (Phase data width)
open HiddenTile.Holly.Home.Nine
open Packet (Has)
open Treadle (lower)

def Contact (x : Row) := Ready x 0 ∧ Has x 0 10 643

def pin (r : Fin 4) := [0,30,56,15][r.val]!
def target (r : Fin 4) : Phase := [3,5,6,1][r.val]!
def patch (x : Row) (r : Fin 4) := lower (orbit x (pin r))
def changed (x : Row) (r : Fin 4) (t : Nat) :=
  if t<period*(pin r) then run x t else run (patch x r) (t-period*(pin r))

variable {x : Row} {i : Phase}

theorem Ready.contact (g : Ready x 0) (n : Nat) :
    Contact (run x (2260808*(n+1))) := by
  refine ⟨g.occurs _,?_⟩
  have h := g.occurs n
  have e : state loop 0 0 (183+1)=0 :=
    (back 0 8).trans (turn8 _)
  have z := Treadle.fromZero h 183 (by rfl) e
  rw [Nat.mul_succ,run_add]
  exact z

theorem live (r : Fin 4) : state loop 0 0 (pin r)=0 := by
  have a := inside 0 1 7 (by decide)
  have b := inside 0 2 10 (by decide)
  have c := front 0 15 (by decide)
  have e : ∀j : Fin 4,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases e r with h|h|h|h
  · rw [h];rfl
  · rw [h];exact a.trans ports.1
  · rw [h];exact b.trans ports.2.2.1
  rw [h];exact c.trans ports.2.2.2.2.1

theorem other (r : Fin 4) : state loop 0 (target r) (pin r)=3 := by
  have a := inside 5 1 7 (by decide)
  have b := inside 6 2 10 (by decide)
  have c := front 1 15 (by decide)
  have e : ∀j : Fin 4,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases e r with h|h|h|h
  · rw [h];rfl
  · rw [h];exact a.trans ports.2.1
  · rw [h];exact b.trans ports.2.2.2.1
  rw [h];exact c.trans ports.2.2.2.2.2

theorem preceding : ∀r : Fin 4,0<pin r → (pin r-1)%23∈[6,9,14] := by decide +kernel

theorem before (r : Fin 4) (k : Nat) (l : pin r=k+1) : loop k=opcode 0 := by
  have a := preceding r (by omega)
  rw [l,Nat.add_sub_cancel] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rw [loop]
  rcases a with h|h|h <;> rw [h] <;> rfl

theorem Contact.ten (g : Contact x) (r : Fin 4) :
    Has (orbit x (pin r)) 0 10 643 := by
  have a := live r
  cases e : pin r with
  | zero => exact g.2
  | succ k =>
    rw [e] at a
    exact Treadle.fromZero g.1 k (before _ _ e) a

theorem Contact.switch (g : Contact x) (r : Fin 4) :
    Aligned (patch x r) loop (pin r) (state loop 0 (target r) (pin r)) := by
  have a := Aligned.after g.1 (pin r)
  rw [Nat.zero_add,live] at a
  rw [other]
  exact Treadle.repin a (g.ten r)

theorem Contact.one (g : Contact x) (r : Fin 4) :
    orbit x (pin r) 7=true ∧ patch x r 7=false ∧
    ∀j,j≠7 → patch x r j=orbit x (pin r) j := by
  refine ⟨(g.ten r 7 (by decide)).symm,rfl,fun j l => ?_⟩
  rw [patch,lower,Carousel.set,if_neg l]

theorem Contact.future (g : Contact x) (r : Fin 4) (t : Nat) (l : pin r≤t) :
    changed x r (period*t) 7=orbit (board (target r)) t 7 := by
  have a := (g.switch r).after (t-pin r)
  have b := (Aligned.after (starts (target r)) (pin r))
  rw [Nat.zero_add] at b
  have c := b.after (t-pin r)
  have h : ∀i : Phase,7<width i := by decide
  have u := a.word 7 (h _)
  have v := c.word 7 (h _)
  rw [changed,if_neg (by unfold period;omega),←Nat.mul_sub]
  have e : orbit (orbit (board (target r)) (pin r)) (t-pin r)=orbit (board (target r)) t := by
    rw [orbit,orbit,orbit,←run_add,←Nat.mul_add,Nat.add_sub_of_le l]
  rw [e] at v
  exact u.symm.trans v

end Rule30.ForwardLoom.Skein
