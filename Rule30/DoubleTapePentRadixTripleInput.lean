import Rule30.DoubleTapePentRadixTripleRun

/-! The three transient data pulses are separate one-site operands.
Choosing their values alone can generate any next triple while leaving
the gate, the current commands and the future schedule in place. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple
open Hub (replace first second third)
open Pair (bits Input)

def setU (x : Row) (b : Bool) := replace (run x 63323) 2863 b
def setV (x : Row) (b : Bool) := replace (run x 65364) 1921 b
def setW (x : Row) (b : Bool) := replace (run x 67405) 979 b
def setUV (x : Row) (u v : Bool) := replace (run (setU x u) 2041) 1921 v
def setUVW (x : Row) (u v w : Bool) := replace (run (setUV x u v) 2041) 979 w

variable {x y : Row} {o : Op} {i : Value} {p : Stream} {n : Nat}

theorem Round.setU (g : Round x i o y) (u : Bool) :
    let z := Triple.setU x u
    run z 1025 2402=emitA o.mix i u ∧
    InB (run z 2041) i o y (emitA o.mix i u) o.v := by
  have h : InA (Triple.setU x u) i o y u := Input.set g.inA u
  have q := h.emit.next
  rw [←run_add] at q
  exact ⟨h.emit.bit,q⟩

theorem Round.setUV (g : Round x i o y) (u v : Bool) :
    let z := Triple.setUV x u v
    run z 1025 1460=emitB i v ∧
    InC (run z 2041) o y (emitA o.mix i u) (emitB i v) o.w := by
  have h : InB (Triple.setUV x u v) i o y (emitA o.mix i u) v :=
    Input.set (g.setU u).2 v
  have q := h.emit.next
  rw [←run_add] at q
  exact ⟨h.emit.bit,q⟩

theorem Ready.dataU (g : Ready x p n i) (u : Bool) :
    let z := setU x u
    run z 1025 2402=emitA (p n).mix i u ∧ run z 2041 1921=(p n).v ∧
    run z 3066 1460=emitB i (p n).v ∧
    Ready (run z 6214) p (n+1) (result (p n) (emitA (p n).mix i u) (emitB i (p n).v)) := by
  have h := g.round.setU u
  have q := h.2.emit
  rw [←run_add] at q
  have a := q.next.emit.finish
  rw [←run_add,←run_add,←run_add] at a
  exact ⟨h.1,Input.bit h.2,q.bit,a⟩

theorem Ready.dataV (g : Ready x p n i) (v : Bool) :
    let z := setV x v
    run z 1025 1460=emitB i v ∧ run z 2041 979=(p n).w ∧
    Ready (run z 4173) p (n+1) (result (p n) (emitA (p n).mix i (p n).u) (emitB i v)) := by
  have h : InB (setV x v) i (p n) (Station.deck (stream p) (n+1))
      (emitA (p n).mix i (p n).u) v := Input.set g.round.inB v
  have q := h.emit.next
  rw [←run_add] at q
  have a := q.emit.finish
  rw [←run_add,←run_add] at a
  exact ⟨h.emit.bit,Input.bit q,a⟩

theorem Ready.dataW (g : Ready x p n i) (w : Bool) :
    let z := setW x w
    let a := emitA (p n).mix i (p n).u
    let b := emitB i (p n).v
    run z 1025 518=emitC (p n).gate a b w ∧
    Ready (run z 2132) p (n+1) (bits a b (emitC (p n).gate a b w)) := by
  have h : InC (setW x w) (p n) (Station.deck (stream p) (n+1))
      (emitA (p n).mix i (p n).u) (emitB i (p n).v) w := Input.set g.round.inC w
  have q := h.emit.finish
  rw [←run_add] at q
  exact ⟨h.emit.bit,q⟩

theorem Ready.alter (g : Ready x p n i) (u v w : Bool) :
    let z := setUVW x u v w
    let a := emitA (p n).mix i u
    let b := emitB i v
    run (setU x u) 1025 2402=a ∧ run (setUV x u v) 1025 1460=b ∧
    run z 1025 518=emitC (p n).gate a b w ∧
    Ready (run z 2132) p (n+1) (bits a b (emitC (p n).gate a b w)) := by
  have t := g.round.setUV u v
  have h : InC (setUVW x u v w) (p n) (Station.deck (stream p) (n+1))
      (emitA (p n).mix i u) (emitB i v) w := Input.set t.2 w
  have q := h.emit.finish
  rw [←run_add] at q
  exact ⟨(g.round.setU u).1,t.1,h.emit.bit,q⟩

theorem Ready.independent (g : Ready x p n i) (a b c : Bool) :
    let u := parity (p n).mix i ^^ a
    let v := third i ^^ b
    let w := eval (p n).gate a b ^^ c
    let z := setUVW x u v w
    run (setU x u) 1025 2402=a ∧ run (setUV x u v) 1025 1460=b ∧ run z 1025 518=c ∧
    Ready (run z 2132) p (n+1) (bits a b c) ∧ InputScan (run z 2132) p (n+1) a b c := by
  have h := g.alter (parity (p n).mix i ^^ a) (third i ^^ b) (eval (p n).gate a b ^^ c)
  simp [emitA,emitB,emitC] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,installed h.2.2.2⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple
