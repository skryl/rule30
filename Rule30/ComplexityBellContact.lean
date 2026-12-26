import Rule30.ComplexityBellEdge
import Rule30.Front
import Rule30.Locality

/-! A single extra input immediately west of the original program.
Its eastbound difference reaches the report at the late date. On the
early outcome it cannot yet have reached even the adjacent site. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Rotor.Bell
open Rule30.Selector.Weighted.Receiver.Live (bell)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] Rule30.run

def edge (n : Nat) : Int := ↑(Program.anchor n)-↑(Program.size n)
def row (v : List Bool) (z : Bool) : Row := fun i =>
  if i=edge v.length then z else Program.board v i

variable {v : List Bool} {i : Int} {t : Nat}

theorem agree (l : edge v.length<i) : Program.board v i=wide v i := by
  unfold Program.board wide Terminal.board
  rw [RingScan.row,RingScan.row]
  split
  · rfl
  unfold edge Program.anchor Program.size Terminal.extent at l
  rw [Terminal.clip,Terminal.clip,if_pos (by unfold Terminal.extent;omega),
    if_pos (by unfold Terminal.extent;omega)]

theorem baseline (v : List Bool) : row v false=Program.board v := by
  funext i
  rw [row]
  split
  · subst i
    exact (Program.blank v _ (.inl (Int.le_refl _))).symm
  rfl

theorem timing (v : List Bool) :
    edge v.length+↑(Program.clock v)=
      if Program.bit v then -10985 else -11153 := by
  unfold edge Program.anchor Program.size Program.clock Program.rank Program.cap
    Terminal.extent Terminal.origin Terminal.date
  cases Program.bit v <;> simp [Bool.toNat] <;> omega

theorem unchanged (z : Bool) (l : t≤Program.clock v) (a : -10984≤i) :
    run (row v z) t i=run (Program.board v) t i := by
  have m := timing v
  apply light_cone
  intro j b _
  exact if_neg (by split at m <;> omega)

theorem report (v : List Bool) (z : Bool) (t : Nat) (l : t≤Program.clock v) :
    bell.fires (run (row v z) t) ↔ t=Program.clock v := by
  have m := (Program.first v (Program.clock v)).mpr rfl
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    apply m.2 t (by omega)
    intro j
    rw [←unchanged z l (by change (-10984:Int)≤ -10984+↑j.val;omega)]
    exact h j
  intro e
  subst t
  intro j
  rw [unchanged z l (by change (-10984:Int)≤ -10984+↑j.val;omega)]
  exact m.1 j

theorem unmodified (v : List Bool) :
    run (Program.board v) (Program.clock v) (-10985)=false := by
  rw [←low v]
  apply light_cone
  intro j l _
  have e := timing v
  have l' : edge v.length≤j := by split at e <;> omega
  by_cases g : j=edge v.length
  · subst j
    exact (Program.blank v _ (.inl (Int.le_refl _))).trans (blank v).symm
  exact agree (by omega)

theorem delivered (v : List Bool) (z : Bool) :
    run (row v z) (Program.clock v) (-10985)=(z && Program.bit v) := by
  have t := timing v
  by_cases b : Program.bit v=true
  · rw [if_pos b] at t
    rw [b,Bool.and_true]
    cases z with
    | false => rw [baseline,unmodified]
    | true =>
      have e : Rightmost (row v true) (Program.board v) (edge v.length) := by
        refine ⟨?_,fun i l => if_neg (by omega)⟩
        rw [row,if_pos rfl,edge,Program.blank v _ (.inl (Int.le_refl _))]
        decide
      have a := (e.after (Program.clock v)).1
      rw [t,unmodified] at a
      cases h : run (row v true) (Program.clock v) (-10985) with
      | true => rfl
      | false => exact False.elim (a h)
  rw [if_neg b] at t
  rw [Bool.eq_false_iff.mpr b,Bool.and_false,←unmodified v]
  exact light_cone fun j l _ => if_neg (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Rotor.Bell
