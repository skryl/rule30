import Rule30.TransitBurstClock

/-!
Feedback does not require a tail prepared for the unbounded register.
On any tail with the finite cache, the rising write made by tick two
is still the raw input at the next operation. It also becomes the
branch input at the next rising command. A separate intervention
theorem tests causality by changing the stored bit after the write.
-/
namespace Rule30.Transit.Burst
open Ruler (frame add front origin)
open HeadContact (Reaches Stops probe write)

theorem Pulse.sense {x : Row} {s : Int} (a : Pulse x s 4) :
    probe x s 4=x (s-4) ∧ write x s 4= !x (s-4) ∧
    (Stops x s 4 ↔ x (s-4)=true) ∧ (Reaches x s 5 ↔ x (s-4)=false) := by
  have q := (HeadContact.reaches_iff a.1).mp a.2
  have e : probe x s 4=x (s-4) := q.read a.1 (by decide)
  refine ⟨e,q.complement a.1 (by decide),?_,?_⟩
  · simp [Stops,a.2,e]
  constructor
  · exact fun h => e.symm.trans (h 4 (by decide) (by decide))
  intro d j l u
  by_cases g : j=4
  · rw [g,e,d]
  exact a.2 j l (by omega)

namespace Cache.Ready
variable {c : Cache} {x : Row} (h : c.Ready x)
include h

/-- Any prepared cache, with no assumption about cells to the left. -/
theorem return_port : (Cache.mk c.p (!c.b)).Ready (frame x 1024) := by
  have t := h.later 8
  rw [turn] at t
  exact t

theorem separated (a : c.p.carry=true) (n : Nat) (l : 0<n) (u : n<8) :
    ¬Pulse (frame x (128*n)) c.p.head 4 := by
  have t := (h.later n).fixed
  have j : (c.after n).p.head=c.p.head := by rw [Port.head,stable];rfl
  rw [j] at t
  rw [t,port,(c.p.pattern a u).2]
  exact Nat.ne_of_gt l

theorem again (a : c.p.carry=true) :
    let s := c.p.head
    let j := -↑c.p.addr
    let z := frame x 1024
    Pulse z s 4 ∧
    write x s 4=frame x 128 j ∧
    z j=write x s 4 ∧ probe z s 4=write x s 4 ∧
    (Stops z s 4 ↔ write x s 4=true) ∧
    (Reaches z s 5 ↔ write x s 4=false) ∧
    write z s 4=probe x s 4 := by
  have u : Pulse (frame x 1024) c.p.head 4 := h.return_port.fixed.mpr a
  have t := u.sense
  have y := h.crossing a
  have b : frame x 1024 (-↑c.p.addr)= !(!c.b) := (h.return_port.memory a).1
  have e : c.p.head-4= -↑c.p.addr := by unfold Port.head;omega
  have v : write x c.p.head 4=c.b := y.2.2.1.trans y.2.2.2.2.2
  rw [e,b,Bool.not_not,← v] at t
  rw [Bool.not_not,← v] at b
  refine ⟨u,y.2.2.1.trans y.2.2.2.1,b,t.1,t.2.2.1,t.2.2.2,?_⟩
  rw [t.2.1,v,y.2.2.2.2.1]

end Cache.Ready

def invert (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

theorem invert_at (x : Row) (j : Int) : Rightmost x (invert x j) j := by
  refine ⟨by simp [invert],fun i h => ?_⟩
  simp [invert,show i≠j by omega]

theorem diagnostic {c : Cache} {x : Row} (h : c.Ready x) (a : c.p.carry=true)
    {t : Nat} (v : t≤1024) :
    let s := c.p.head
    let y := frame (invert (frame x t) (s-4)) (1024-t)
    Pulse y s 4 ∧ (Stops y s 4 ↔ write x s 4=false) ∧
      (Reaches y s 5 ↔ write x s 4=true) := by
  let s := c.p.head
  let y := frame (invert (frame x t) (s-4)) (1024-t)
  have d : Rightmost (frame x 1024) y (s-4) := by
    have q := front (invert_at (frame x t) (s-4)) (1024-t)
    rw [← add,Nat.add_sub_of_le v] at q
    exact q
  have z := h.again a
  have m : Pulse y s 4 := by
    have q : Pulse (frame x 1024) s 4 := z.1
    have e : y s=true := (d.2 s (by omega)).symm.trans q.1
    refine ⟨e,(HeadContact.reaches_iff e).mpr ?_⟩
    intro i l r
    have f := (HeadContact.reaches_iff q.1).mp q.2
    exact (d.2 i l).symm.trans (f i l r)
  have e : s-4= -↑c.p.addr := by unfold s Port.head;omega
  have q : frame x 1024 (s-4)=write x s 4 := by rw [e];exact z.2.2.1
  have p := d.1
  rw [q] at p
  have r : y (s-4)= !(write x s 4) :=
    (show ∀ a b : Bool, a≠b → b= !a by decide) _ _ p
  have w := m.sense
  rw [r] at w
  exact ⟨m,by simpa using w.2.2.1,by simpa using w.2.2.2⟩

end Rule30.Transit.Burst
