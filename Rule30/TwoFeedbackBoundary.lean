import Rule30.TwoFeedbackControlInput

/-!
Direct flags for the three-letter alphabet. Two cells on the
initial tape encode a predicate of its first three letters. To
prove the far sample, replay a finite packed tape and use the
uniqueness of every shielded preimage.
-/
namespace Rule30.Two.Feedback.Control.Boundary
open Recurrent Recurrent.Line Packet Plan.Packed Routing Routing.Op

private def tapeAt (c : Letter) (y : Row) : Word → Row
  | [] => (cmd c).load y
  | q::w => (cmd q).load (tapeAt c y w)

private def check (c : Letter) (z : Nat) : Word → Bool
  | [] => agree 2 z (opcode c >>> 17)
  | q::w => agree 19 (z >>> (19*w.length+2)) (opcode q) && check c (evolve z 13) w

private theorem pin (c : Letter) (y : Row) {w : Word} {z : Nat} {x : Row}
    (h : Has x (-19*w.length-2) (26*w.length+2) z) (p : check c z w=true) :
    Pins x (19*w.length+2) (tapeAt c y w) := by
  induction w generalizing z x with
  | nil =>
    have a : Has x (-2) 2 (opcode c >>> 17) := h.replace (by decide) p
    have b : Has ((cmd c).load y) (-19) 19 (opcode c) := (ready (cmd_safe c) y).1
    intro i lo hi
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add] at lo
    let j := (i+2).toNat
    have f := a j (by unfold j;omega)
    rw [Nat.testBit_shiftRight,b _ (by unfold j;omega),
      show -19+↑(17+j)=i by unfold j;omega,show -2+↑j=i by unfold j;omega] at f
    exact f.symm
  | cons q w ih =>
    rw [check,Bool.and_eq_true] at p
    rw [List.length_cons] at h ⊢
    have b : Has x (-19) 19 (z >>> (19*w.length+2)) := by
      intro i hi
      rw [Nat.testBit_shiftRight,h _ (by omega)]
      congr 1
      omega
    have a : (cmd q).Present x := b.replace (Nat.le_refl 19) p.1
    have v : Has ((cmd q).turn x) (-19*w.length-2) (26*w.length+2) (evolve z 13) := by
      intro i hi
      rw [h.after (m:=26*w.length+2) 13 (by omega) _ hi,Routing.Op.turn]
      change _=run x 13 (_+13-19)
      congr 1
      omega
    have f := ih v p.2
    have u := ready (cmd_safe q) (tapeAt c y w)
    rw [tapeAt,show 19*(w.length+1)+2=(cmd q).width+(19*w.length+2) by change _=19+_;omega]
    apply recover (cmd_safe q) a u.1
    intro i lo hi
    rw [u.2 i hi]
    exact f i lo hi

private def prefix3 (a b : Letter) : Word :=
  a::(List.replicate 41 0 ++ b::List.replicate 41 0)

private def packed (a b c : Letter) : Nat :=
  let z := [
    0x88e0dd4eb7dae3fa6305bb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78c5acee21a62f17f100ccce44135a8d3ddf2d14599813362e0a8ca61be3845e0662a0deb48f591892ef82d907cf715fd5fad29bac39012fa26a6c18f9c541c5f653c5f9818ada09432ce69c913dd5f6034dfdea6e0bca44bd0be9cda185a4eab104772ff5,
    0x88e0dd4eb7dae3fa6305bb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78dce9810104a1b5ce54f568a6af65b015577cc6ddd27c0b9a828dd139deca63b381ba1f578a301b496429aef1d8fd611c96cb74cd3d5f0f7e2e5c3fc91cd9831fb172d907a594251a09055ad31f114261cd77d00e6cea1c964eb3305edc26168dc3c12719,
    0x88e0dd4eb7dae3fa6305bb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78e229377c4efea622dce28350bef6b8af88b66746731b5aec4ff4ba86236f98282d53c33999638305368b115271ee5287b3cb653226663e135da4c2938909ae03a550957842ea8b962eb235d68355212bf3d55bfdd00cb4a6a3b38123943977f34c3baac0,
    0xe49bbbcd47ea4ed197fdbb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78c5acee21a62f17f100ccce44135a8d3ddf2d14599813362e0a8ca61be3845e0662a0deb48f591892ef82d907cf715fd5fad29bac39012fa26a6c18f9c541c5f653c5f9818ada09432ce69c913dd5f6034dfdea6e0bca44bd0be9cda185a4eab104772ff5,
    0xe49bbbcd47ea4ed197fdbb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78dce9810104a1b5ce54f568a6af65b015577cc6ddd27c0b9a828dd139deca63b381ba1f578a301b496429aef1d8fd611c96cb74cd3d5f0f7e2e5c3fc91cd9831fb172d907a594251a09055ad31f114261cd77d00e6cea1c964eb3305edc26168dc3c12719,
    0xe49bbbcd47ea4ed197fdbb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78e229377c4efea622dce28350bef6b8af88b66746731b5aec4ff4ba86236f98282d53c33999638305368b115271ee5287b3cb653226663e135da4c2938909ae03a550957842ea8b962eb235d68355212bf3d55bfdd00cb4a6a3b38123943977f34c3baac0,
    0x197de76ca13c96d197fdbb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78c5acee21a62f17f100ccce44135a8d3ddf2d14599813362e0a8ca61be3845e0662a0deb48f591892ef82d907cf715fd5fad29bac39012fa26a6c18f9c541c5f653c5f9818ada09432ce69c913dd5f6034dfdea6e0bca44bd0be9cda185a4eab104772ff5,
    0x197de76ca13c96d197fdbb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78dce9810104a1b5ce54f568a6af65b015577cc6ddd27c0b9a828dd139deca63b381ba1f578a301b496429aef1d8fd611c96cb74cd3d5f0f7e2e5c3fc91cd9831fb172d907a594251a09055ad31f114261cd77d00e6cea1c964eb3305edc26168dc3c12719,
    0x197de76ca13c96d197fdbb00c7ebaa74f1b48a661317dcc742d00d668d0b26ba6d64f90eea21bebe1fe6f636f629b81628491c66b75697e46f75814144769ca2f1be481707a8da88426b49fba0a90e103cc41c1da059849a6136dc7dfd2a40706298e78e229377c4efea622dce28350bef6b8af88b66746731b5aec4ff4ba86236f98282d53c33999638305368b115271ee5287b3cb653226663e135da4c2938909ae03a550957842ea8b962eb235d68355212bf3d55bfdd00cb4a6a3b38123943977f34c3baac0][3*a.val+b.val]!
  let t := if c=0 then 0 else if c=1 then 1 else 3
  4*z+(if b=0 then t else if c=2 then 1 else 3-t)

def zero (b c : Letter) := if b=0 then decide (c≠0) else decide (c≠1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem checked (a b c : Letter) :
    check c (packed a b c) (prefix3 a b)=true ∧
    (packed a b c).testBit 0=zero b c ∧ (opcode a).testBit 18=decide (a≠2) := by
  decide +revert +kernel

theorem flags {r y : Row} {a b c : Letter} {w : Word} {l : Level}
    (h : Holds r (a::b::c::w) y l) : r (-1598)=zero b c ∧ r (-1)=decide (a≠2) := by
  let x : Row := fun i => (packed a b c).testBit (i+1598).toNat
  have f : Has x (-19*(prefix3 a b).length-2) (26*(prefix3 a b).length+2) (packed a b c) := by
    intro i _
    have e : (prefix3 a b).length=84 := by simp [prefix3]
    simp only [x,e]
    congr 1
    omega
  obtain ⟨u,v,g⟩ := checked a b c
  have p := pin c (Line.clock 41 (load w y)) f u
  have d : LeftEq r (tapeAt c (Line.clock 41 (load w y)) (prefix3 a b)) := h.base
  have t : Has r (-19) 19 (opcode a) := (readied (cmd_safe a) h.base).1
  refine ⟨?_,(t 18 (by decide)).symm.trans g⟩
  rw [d _ (by decide),← p _ (by simp [prefix3]) (by decide)]
  exact v

end Rule30.Two.Feedback.Control.Boundary
