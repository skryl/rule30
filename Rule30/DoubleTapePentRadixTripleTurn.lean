import Rule30.DoubleTapePentRadixTriplePin

/-! From the three old commands to the three new digits, including
the causal action of each of the first two writes on the last one. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple
open Hub (first second third replace)
open Pair (Input bits)

def putA (x : Row) (a : Bool) := replace (run x 64348) 2402 a
def putB (x : Row) (b : Bool) := replace (run x 66389) 1460 b
def putC (x : Row) (c : Bool) := replace (run x 68430) 518 c
def putAB (x : Row) (a b : Bool) := replace (run (putA x a) 2041) 1460 b
def putABC (x : Row) (a b c : Bool) := replace (run (putAB x a b) 2041) 518 c

variable {x y : Row} {i : Value} {o : Op} {a b : Bool}

theorem Round.outA (g : Round x i o y) : OutA (run x 64348) i o y o.u := by
  have h := g.inA.emit
  rwa [←run_add] at h

theorem Round.inB (g : Round x i o y) : InB (run x 65364) i o y (emitA o.mix i o.u) o.v := by
  have h := g.outA.next
  rwa [←run_add] at h

theorem Round.outB (g : Round x i o y) : OutB (run x 66389) i o y (emitA o.mix i o.u) o.v := by
  have h := g.inB.emit
  rwa [←run_add] at h

theorem Round.inC (g : Round x i o y) :
    InC (run x 67405) o y (emitA o.mix i o.u) (emitB i o.v) o.w := by
  have h := g.outB.next
  rwa [←run_add] at h

theorem Round.outC (g : Round x i o y) :
    OutC (run x 68430) o y (emitA o.mix i o.u) (emitB i o.v) o.w := by
  have h := g.inC.emit
  rwa [←run_add] at h

theorem Round.inputs (g : Round x i o y) :
    run x 63323 2863=o.u ∧ run x 65364 1921=o.v ∧ run x 67405 979=o.w :=
  ⟨Input.bit g.inA,Input.bit g.inB,Input.bit g.inC⟩

theorem Round.pins (g : Round x i o y) :
    run x 64348 2402=emitA o.mix i o.u ∧
    run x 66389 1460=emitB i o.v ∧
    run x 68430 518=emitC o.gate (run x 64348 2402) (run x 66389 1460) o.w := by
  rw [g.outA.bit,g.outB.bit,g.outC.bit]
  exact ⟨rfl,rfl,rfl⟩

theorem Round.raw (g : Round x i o y) :
    run x 64348 2402=((o.mix && run x 60242 4289) ^^ run x 61269 3815 ^^ run x 63323 2863) ∧
    run x 66389 1460=(run x 62296 3341 ^^ run x 65364 1921) ∧
    run x 68430 518=(eval o.gate (run x 64348 2402) (run x 66389 1460) ^^ run x 67405 979) := by
  rw [g.scan.one.bit,g.scan.two.bit,g.scan.three.bit,g.inputs.1,g.inputs.2.1,g.inputs.2.2]
  exact g.pins

theorem Round.head (g : Round x i o y) (b : Bool) :
    Packet (run (Triple.changed x b) 9295) y (advance o (Opcode.action i b)) := by
  have h := (g.changed b).emit.next.emit.next.emit.finish
  rwa [←run_add,←run_add,←run_add,←run_add,←run_add,←run_add] at h

theorem Round.afterA (g : Round x i o y) (a : Bool) :
    OutB (run (putA x a) 2041) i o y a o.v := by
  have h := (g.outA.send a).emit
  rwa [←run_add] at h

theorem Round.afterB (g : Round x i o y) (b : Bool) :
    OutC (run (putB x b) 2041) o y (emitA o.mix i o.u) b o.w := by
  have h := (g.outB.send b).emit
  rwa [←run_add] at h

theorem Round.afterAB (g : Round x i o y) (a b : Bool) :
    OutC (run (putAB x a b) 2041) o y a b o.w := by
  have h := ((g.afterA a).send b).emit
  rwa [←run_add] at h

theorem Round.gate (g : Round x i o y) (a b : Bool) :
    run (putA x a) 2041 1460=emitB i o.v ∧
    run (putAB x a b) 2041 518=emitC o.gate a b o.w ∧
    Packet (run (putAB x a b) 3148) y (result o a b) := by
  have h := (g.afterAB a b).finish
  rw [←run_add] at h
  exact ⟨(g.afterA a).bit,(g.afterAB a b).bit,h⟩

theorem Round.writeA (g : Round x i o y) (a : Bool) :
    run (putA x a) 4082 518=emitC o.gate a (emitB i o.v) o.w ∧
    Packet (run (putA x a) 5189) y (result o a (emitB i o.v)) := by
  have h := (g.afterA a).next.emit
  rw [←run_add,←run_add] at h
  have q := h.finish
  rw [←run_add] at q
  exact ⟨h.bit,q⟩

theorem Round.writeB (g : Round x i o y) (b : Bool) :
    Packet (run (putB x b) 3148) y (result o (emitA o.mix i o.u) b) := by
  have h := (g.afterB b).finish
  rwa [←run_add] at h

theorem Round.writeC (g : Round x i o y) (c : Bool) :
    Packet (run (putC x c) 1107) y (bits (emitA o.mix i o.u) (emitB i o.v) c) :=
  g.outC.send c

theorem Round.write (g : Round x i o y) (a b c : Bool) :
    Packet (run (putABC x a b c) 1107) y (bits a b c) := (g.afterAB a b).send c

end Rule30.HiddenTile.Holly.Home.Radix.Triple
