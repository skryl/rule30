import Rule30.DoubleTapePentRadixTripleStreamPins

/-! The data inputs, the enabling command, and both operand writes
can be tested separately on the working physical installation. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Hub (first)
open Pair (bits Input)

variable {x y : Row} {i : Value} {g : Gate} {h u v : Bool} {d : Data}

theorem In1.pins (s : In1 x y g h u v) :
    x 2863=u ∧ run x 1025 2402=(h && u) ∧ run x 2041 1921=v ∧
    run x 3066 1460=(h && v) ∧ run x 5107 518=(h && eval g u v) ∧
    Packet (run x 6214) y (store g h u v) := by
  have r := s.emit.next
  rw [←run_add] at r
  have t := r.emit
  rw [←run_add] at t
  have l := t.next.emit
  rw [←run_add,←run_add] at l
  have p := l.finish
  rw [←run_add] at p
  exact ⟨Input.bit s,s.emit.bit,Input.bit r,t.bit,l.bit,p⟩

theorem Visit.pins (s : Visit x i g d y) :
    run x 60242 4289=Hub.first i ∧
    run x 63323 2863=d.1 ∧ run x 64348 2402=(Hub.first i && d.1) ∧
    run x 65364 1921=d.2 ∧ run x 66389 1460=(Hub.first i && d.2) ∧
    run x 68430 518=(Hub.first i && eval g d.1 d.2) := by
  obtain ⟨u,a,v,b,c,_⟩ := s.arrived.pins
  rw [←run_add] at a v b c
  exact ⟨s.first.issue.bit,u,a,v,b,c⟩

theorem Visit.raw (s : Visit x i g d y) :
    let t := run x 60242 4289
    run x 64348 2402=(t && run x 63323 2863) ∧
    run x 66389 1460=(t && run x 65364 1921) ∧
    run x 68430 518=(t && eval g (run x 64348 2402) (run x 66389 1460)) := by
  obtain ⟨r,u,a,v,b,c⟩ := s.pins
  dsimp only
  rw [r,u,a,v,b,c]
  cases Hub.first i <;> simp

theorem Visit.branch (s : Visit x i g d y) (a : Hub.third i=false) (t : Bool) :
    let z := changed x t
    run z 3081 2863=d.1 ∧ run z 4106 2402=(t && d.1) ∧
    run z 5122 1921=d.2 ∧ run z 6147 1460=(t && d.2) ∧
    run z 8188 518=(t && eval g d.1 d.2) ∧
    Packet (run z 9295) y (store g t d.1 d.2) := by
  have f : Hub.first (Opcode.action i t)=t :=
    (by decide +kernel : ∀j : Value,∀b : Bool,Hub.third j=false → Hub.first (Opcode.action j b)=b) i t a
  have r := (s.alter t).pins
  rwa [f,←run_add,←run_add,←run_add,←run_add,←run_add] at r

theorem Visit.inputs (s : Visit x i g d y) (u v : Bool) :
    run (setU x u) 1025 2402=(Hub.first i && u) ∧
    run (setUV x u v) 1025 1460=(Hub.first i && v) ∧
    run (setUV x u v) 3066 518=(Hub.first i && eval g u v) ∧
    Packet (run (setUV x u v) 4173) y (store g (Hub.first i) u v) := by
  have a : In1 (setU x u) y g (Hub.first i) u d.2 := Input.set s.arrived u
  have t := a.emit.next
  rw [←run_add] at t
  have b : In2 (setUV x u v) y g (Hub.first i) u v := Input.set t v
  have c := b.emit.next.emit
  rw [←run_add,←run_add] at c
  have l := c.finish
  rw [←run_add] at l
  exact ⟨a.emit.bit,b.emit.bit,c.bit,l⟩

theorem Visit.gate (s : Visit x i g d y) (l : Hub.first i=true) (a b : Bool) :
    run (putA x a) 2041 1460=d.2 ∧
    run (putAB x a b) 2041 518=eval g a b ∧
    Packet (run (putAB x a b) 3148) y (bits a b (eval g a b)) := by
  have h := s.arrived.emit
  rw [←run_add,l] at h
  have q := (h.send a).emit
  rw [←run_add,Bool.true_and] at q
  have r := (q.send b).emit
  rw [←run_add,Bool.true_and] at r
  have t := r.finish
  rw [←run_add] at t
  exact ⟨by simpa using q.bit,by simpa using r.bit,by simpa [store] using t⟩

theorem Visit.last (s : Visit x i g d y) (c : Bool) :
    Packet (run (putC x c) 1107) y (bits (Hub.first i && d.1) (Hub.first i && d.2) c) := by
  have t := s.arrived.emit.next.emit.next.emit
  rw [←run_add,←run_add,←run_add,←run_add,←run_add] at t
  exact t.send c

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
