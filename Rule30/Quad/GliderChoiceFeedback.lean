import Rule30.Quad.GliderChoiceRun
import Rule30.Quad.GliderChoiceRelease

/-! The launch delay and the next address as functions of the
selected write, both on the ordinary orbit and after undoing
only that write. A signed timing convention groups two stations
into an increment, a decrement or no net change. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet

variable {x : Row} {j : Int} {s : Stream} {p q : Bool}

def next (x : Row) (j : Int) (p : Bool) := frame x 34 (address j p)

theorem Machine.feedback (h : Machine x j q s) (i : Nat) :
    let p := state s q (i+1)
    let k := bus j i
    let y := frame x (stamp s q i+2114)
    let a := next y k p
    Probe y k p true ∧ a=p ∧ frame y 2114 (k-2748)=(!a) ∧
    count s q (i+1)=count s q i+(!a).toNat ∧
    state s q (i+2)=choose (s (i+1)) a ∧
    Read (frame x (stamp s q (i+1)+2114)) (bus j (i+1))
      (choose (s (i+1)) a) true false (drop s (i+2)) := by
  have r := h.read i
  have u : next (frame x (stamp s q i+2114)) (bus j i) (state s q (i+1))=state s q (i+1) := by
    rw [next,r.probe.selected.2.1]
    cases state s q (i+1) <;> decide
  have z := r.write.2.2.2.2
  rw [show Table.pick true false (state s q (i+1))=(!(state s q (i+1))) by
    cases state s q (i+1) <;> decide] at z
  dsimp only
  rw [u]
  exact ⟨r.probe,rfl,z,rfl,rfl,h.read (i+1)⟩

theorem Read.reverse (h : Read x j p true false s) :
    let y := undo x j p
    frame x 34 (address j p)=p ∧ y (address j p)=(!p) ∧
    Read (frame x (7088+46*(!p).toNat)) (j-9266) (choose (s 0) p) true false (drop s 1) ∧
    Read (frame y (7054+46*p.toNat)) (j-9266) (choose (s 0) (!p)) true false (drop s 1) := by
  obtain ⟨g,u,_,_,_,a,b⟩ := h.chooseTime
  have v := a.stage.2
  have w := b.stage.2
  rw [←add,show j-6513-2753=j-9266 by omega,show 4974+46*(!p).toNat+2114=7088+46*(!p).toNat by omega] at v
  rw [←add,show j-6513-2753=j-9266 by omega,show 4940+46*p.toNat+2114=7054+46*p.toNat by omega] at w
  exact ⟨g.selected.2.1.trans (by cases p <;> decide),u.trans g.selected.1,v,w⟩

def level (s : Stream) (q : Bool) (i : Nat) : Int := ↑(count s q (2*i))-↑i

theorem level_step (s : Stream) (q : Bool) (i : Nat) :
    let a := state s q (2*i+1)
    let b := state s q (2*i+2)
    level s q (i+1)=level s q i+(if a then (if b then -1 else 0) else (if b then 0 else 1)) := by
  unfold level
  rw [show 2*(i+1)=2*i+1+1 by omega,count,count]
  dsimp only
  cases state s q (2*i+1) <;> cases state s q (2*i+2) <;> simp <;> omega

theorem Machine.compare (h : Machine x j q s) (i : Nat) (e : 0≤level s q i) :
    Probe (frame x (14222*i+2114)) (bus j (2*i)) (state s q (2*i+1)) (level s q i==0) := by
  have g := h.visit (2*i) i (by unfold level at e;omega)
  rw [show clock (2*i)+46*i=14222*i+2114 by unfold clock;omega,
    show (i==count s q (2*i))=(level s q i==0) by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq];unfold level;omega] at g
  exact g

theorem Machine.positive (h : Machine x j q s) (i : Nat) (e : 0<level s q i) :
    Idle (frame x (14222*i+2114)) (bus j (2*i)) (drop s (2*i+1)) := by
  unfold level at e
  have g := ((h.pending (2*i)).skip (i:=i) (by omega)).idle (by omega)
  rwa [←add,show clock (2*i)+46*i=14222*i+2114 by unfold clock;omega] at g

end Rule30.Quad.Glider.Choice
