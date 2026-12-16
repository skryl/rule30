import Rule30.DoubleTapePentRadixShiftPins

/-! Placement and intervention laws, with all sites measured in
the original stationary coordinate system. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Hub (first second replace)
open Pair (bits digits Input)

def putBC (x : Row) (b c : Bool) := replace (run (putB x b) 2041) 518 c

variable {x y : Row} {i : Value} {h j u v : Bool} {d : Data}

theorem In1.pins (s : In1 x y h j u v) :
    x 2863=u ∧ run x 1025 2402=left h j u ∧ run x 2041 1921=v ∧
    run x 3066 1460=middle h j u v ∧ run x 5107 518=right h j v ∧
    Packet (run x 6214) y (store h j u v) := by
  have r := s.emit.next
  rw [←run_add] at r
  have t := r.emit
  rw [←run_add] at t
  have l := t.next.emit
  rw [←run_add,←run_add] at l
  have p := l.finish
  rw [←run_add] at p
  exact ⟨Input.bit s,s.emit.bit,r.bit,t.bit,l.bit,p⟩

theorem Visit.pins (s : Visit x i d y) :
    run x 60242 4289=Hub.first i ∧ run x 61269 3815=Hub.second i ∧
    run x 63323 2863=d.1 ∧ run x 64348 2402=left (Hub.first i) (Hub.second i) d.1 ∧
    run x 65364 1921=d.2 ∧ run x 66389 1460=middle (Hub.first i) (Hub.second i) d.1 d.2 ∧
    run x 68430 518=right (Hub.first i) (Hub.second i) d.2 := by
  obtain ⟨u,a,v,b,c,_⟩ := s.arrived.pins
  rw [←run_add] at a v b c
  exact ⟨s.first.issue.bit,s.second.issue.bit.trans (Seven.rotated i).1,u,a,v,b,c⟩

theorem Visit.raw (s : Visit x i d y) :
    let e := run x 60242 4289
    let l := run x 61269 3815
    let a := run x 63323 2863
    let b := run x 65364 1921
    run x 64348 2402=(l || (e && a)) ∧
    run x 66389 1460=(e && if l then a else b) ∧
    run x 68430 518=(e && l && b) := by
  obtain ⟨t,j,u,a,v,b,c⟩ := s.pins
  dsimp only
  rw [t,j,u,v]
  exact ⟨a,b,c⟩

theorem Visit.inputs (s : Visit x i d y) (u v : Bool) :
    let a := Hub.first i
    let b := Hub.second i
    run (setU x u) 1025 2402=left a b u ∧
    run (setU x u) 2041 1921=d.2 ∧
    run (setUV x u v) 1025 1460=middle a b u v ∧
    run (setUV x u v) 3066 518=right a b v ∧
    Packet (run (setUV x u v) 4173) y (store a b u v) := by
  have a : In1 (setU x u) y (Hub.first i) (Hub.second i) u d.2 := Input.set s.arrived u
  have t := a.emit.next
  rw [←run_add] at t
  have b : In2 (setUV x u v) y (Hub.first i) (Hub.second i) u v := t.set v
  have c := b.emit.next.emit
  rw [←run_add,←run_add] at c
  have l := c.finish
  rw [←run_add] at l
  exact ⟨a.emit.bit,t.bit,b.emit.bit,c.bit,l⟩

theorem Visit.branch (s : Visit x (bits h j false) d y) (e : Bool) :
    let z := changed x e
    run z 3081 2863=d.1 ∧ run z 4106 2402=left e j d.1 ∧ run z 5122 1921=d.2 ∧
    run z 6147 1460=middle e j d.1 d.2 ∧ run z 8188 518=right e j d.2 ∧
    Packet (run z 9295) y (store e j d.1 d.2) := by
  have f : Opcode.action (bits h j false) e=bits e j false :=
    (by decide +kernel : ∀a b c : Bool,Opcode.action (bits a b false) c=bits c b false) h j e
  have r := (s.alter e).pins
  rwa [f,(digits _ _ _).1,(digits _ _ _).2.1,←run_add,←run_add,←run_add,←run_add,←run_add] at r

theorem Visit.forceB (s : Visit x (bits true true false) d y) (a : Bool) :
    Out3 (run (putB x a) 2041) y true true a d.2 := by
  have h := s.arrived.emit.next.emit
  rw [←run_add,←run_add,←run_add,(digits _ _ _).1,(digits _ _ _).2.1] at h
  have r := (h.send a).emit
  rwa [←run_add] at r

theorem Visit.forceC (s : Visit x (bits true true false) d y) (b : Bool) :
    Packet (run (putC x b) 1107) y (bits true d.1 b) := by
  have t := s.arrived.emit.next.emit.next.emit
  rw [←run_add,←run_add,←run_add,←run_add,←run_add,(digits _ _ _).1,(digits _ _ _).2.1] at t
  exact t.send b

theorem Visit.both (s : Visit x (bits true true false) d y) (a b : Bool) :
    run (putB x a) 2041 518=d.2 ∧ Packet (run (putBC x a b) 1107) y (bits true a b) :=
  ⟨(s.forceB a).bit,(s.forceB a).send b⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
