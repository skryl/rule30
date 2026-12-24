import Rule30.CouplerStripeSelectLatchPoll

/-! Start with an actual addressed write, make any finite sequence of requests for its new first record and let that physical value select a later write. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def wire (y : Row) (i : Int) (rs : List Op) (r : Record) (b : Bool) :=
  let j := pos i rs
  input (Code.build (tape y i rs) j r 0) (port j 0) (b,false)

theorem enterLine (y : Row) (i : Int) (l : 0≤i) (rs : List Op) (r : Record) (b : Bool) :
    let x := wire y i rs r b
    let j := pos i rs
    Ready x j 0 r b ∧
    Has (right x 64) y i rs (emit r b,left r b) := by
  dsimp only
  have a : 0≤pos i rs := by unfold pos;omega
  have w : 0≤port (pos i rs) 0 := by unfold port;omega
  have d : Dock (wire y i rs r b) (Code.build (tape y i rs) (pos i rs) r 0)
      (port (pos i rs) 0) b := by
    refine ⟨(initial _ _ (b,false) w).lower,?_,?_⟩
    · unfold wire
      rw [input,if_neg (by omega),if_neg (by omega),if_pos rfl]
    unfold wire
    rw [input,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  have g := d.ready a
  have q := g.contact
  refine ⟨g,(d.next a).lower,?_⟩
  exact starter _ _ _ _ q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1

theorem recovered (y : Row) (i : Int) (l : 0≤i) (bs : List Bool) (r : Record) (b : Bool) :
    let rs := asks (bs++[false])
    let x := wire y i rs r b
    let v := 64+(66*(asks bs).length+66+66)
    let j := pos i rs
    Dock (right x v) y i (right x 64 (j+2)) := by
  dsimp only
  obtain ⟨g,h⟩ := enterLine y i l (asks (bs++[false])) r b
  have c := g.contact.2.1
  rw [show delay 0=64 by decide] at c
  rw [c,Switch.Register.add]
  exact releaseLast y i l bs _ h

theorem chooseAgain (ys : List Gate.Op) (bs : List Bool) (r s : Record) (b : Bool) :
    let qs := Gate.Op.put 0 s::ys
    let rs := asks (bs++[false])
    let i := Gate.size qs
    let x := wire (Gate.tape qs) i rs r b
    let j := pos i rs
    let v := 64+(66*(asks bs).length+66+66)
    let p := right x 64 (j+2)
    p=(r.p ^^ b) ∧
    right x v i=p ∧
    Action x v (Gate.size ys) 0 s p ∧
    Gate.Has (right x (v+64)) ys (emit s p) := by
  dsimp only
  let qs := Gate.Op.put 0 s::ys
  have u := Gate.positive qs
  have v := Gate.positive ys
  have h := recovered (Gate.tape qs) (Gate.size qs) (by omega) bs r b
  have g := (enterLine (Gate.tape qs) (Gate.size qs) (by omega)
    (asks (bs++[false])) r b).1.contact.2.1
  rw [show delay 0=64 by decide] at g
  refine ⟨g,h.command.1,?_,?_⟩
  · unfold qs at h
    rw [Gate.size,Gate.tape] at h
    exact (h.ready (by omega)).act
  have k := Gate.step (a:=.put 0 s) (xs:=ys) h
  rw [←Switch.Register.add,Gate.ticks,show delay 0=64 by decide] at k
  exact k

end Rule30.WriteChain.Select.Latch
