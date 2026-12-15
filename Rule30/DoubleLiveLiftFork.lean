import Rule30.DoubleLiveLiftEdit

/-!
A physical, same-time intervention. The unedited and edited
launches decode opposite transfers at the same tick, with the
same unary register at the same addresses. Each orbit still obeys
the stationary alarm specification.
-/
namespace Rule30.Two.Lift
open Ruler (frame add)
open Ladder (install beat)
open LiveCycle (view Quiet)
open LiveCycle.Relay (translate)

def written (t n : Nat) := t+310*stride n
def launch (t i n : Nat) := t+310*waitFor i n
def extra (i n : Nat) := 310*(waitFor i n-stride n)

def edit (x : Row) (t n : Nat) (a : Int) :=
  LiveCycle.Relay.flip (run x (written t n)) (↑(written t n)+a)

def Fork (r : Nat → Int) (x : Row) (t i n : Nat) :=
  let j := level n i
  let a := r j
  let y := edit x t n a
  let u := run x (launch t i n)
  let v := run y (extra i n)
  let w := view u ↑(launch t i n)
  let z := view v ↑(launch t i n)
  written t n+extra i n=launch t i n ∧
    run x (written t n) (↑(written t n)+a)=false ∧
    y (↑(written t n)+a)=true ∧ Quiet y ∧ Rightmost z w a ∧
    Rel ⟨.back false,0,n⟩ u ∧ Rel ⟨.drain,n,0⟩ v ∧
    ∃ q, (∀ b≤j, q b=r b) ∧ Window r w i n false (2*n) ∧ Window q z i n true (2*n)

variable {r : Nat → Int} {i j n t k : Nat}

theorem viewed (x : Row) (t n : Nat) (a : Int) :
    view (edit x t n a) ↑(written t n)=LiveCycle.Relay.flip (slow (frame x t) n 1) a := by
  funext k
  rw [edit,view,LiveCycle.Relay.flip,LiveCycle.Relay.flip,slow,Nat.mul_one,beat,
    ←add,←Ladder.align,view,written]
  simp

theorem Window.fork (h : Window r (frame (install i j) t) k n true 0)
    (a : Ladder.endTime i j≤written t n) (l : 11<↑(written t n)+r (level n k)) :
    Fork r (install i j) t k n := by
  have p := h.later
  have f := Ladder.tail i j
  rw [←Ladder.encoded] at f
  obtain ⟨g,e,b,c,q,s,h'⟩ := h.edit f
  have z : Quiet (Lift.edit (install i j) t n (r (level n k))) := by
    apply Ladder.quiet_late a
    intro v u
    rw [Lift.edit,LiveCycle.Relay.flip,decide_eq_false (by omega),Bool.xor_false]
  have eq : written t n+extra k n=launch t k n := by unfold written extra launch;omega
  have old : Quiet (run (install i j) (launch t k n)) := by
    intro v
    rw [←run_add,Ladder.fires]
    unfold Ladder.endTime at a
    unfold LiveCycle.delay Transfer.last
    omega
  have v : view (run (Lift.edit (install i j) t n (r (level n k))) (extra k n)) ↑(launch t k n)=
      change (frame (install i j) t) (r (level n k)) k n := by
    rw [←eq,Int.natCast_add,translate,viewed];rfl
  have w : view (run (install i j) (launch t k n)) ↑(launch t k n)=
      beat (frame (install i j) t) (waitFor k n) := by rw [Ladder.align,launch,add];rfl
  rw [←v] at h' e
  rw [←w] at g e
  refine ⟨eq,?_,?_,z,e,?_,?_,q,s,g,h'⟩
  · rw [slow,Nat.mul_one,beat,←add,←Ladder.align] at b
    exact b
  · rw [←viewed] at c
    exact c
  · rw [←Ladder.start_Y,←g.readback]
    exact .move (.run g) old
  rw [←Ladder.start_X,←h'.readback]
  exact .move (.run h') (z.after _)

end Rule30.Two.Lift
