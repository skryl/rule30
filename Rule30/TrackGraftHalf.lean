import Rule30.TrackGraftProjection

/-! One half of an aligned group fits in the slightly wider layout.
There is room for one more turn, including the transition from a
single zero to the empty word. -/
namespace Rule30.TrackGraft
open TrackBrake (fuse)
open DoubleRelay.Bobbin
set_option Elab.async false

variable {d i k : Nat} {p : Pair}

def Group.pad (g : Group d) : Group (d+1) :=
  ⟨fun j => if l : j.val<2^d then g.free ⟨j.val,l⟩ else false,g.bit⟩

theorem Group.at_index (g : Group d) (l : i<2^d) :
    g.pairs[i]?=some (g.free ⟨i,l⟩,g.bit) := by
  rw [Group.pairs,Group.heads,List.getElem?_eq_getElem (by simpa using l),List.getElem_map,
      List.getElem_ofFn]

theorem Group.padded (g : Group d) (l : i<2^d) : g.pad.pairs[i]?=g.pairs[i]? := by
  rw [g.at_index l,g.pad.at_index (by rw [Nat.pow_succ];omega)]
  simp [Group.pad,l]

theorem Group.partial (g : Group d) (l : i≤2^d) (t : k≤d+2) :
    prior (d+1) k g.pairs i=g.pad.outline i k := by
  have a := partial_group g.pad (m:=i) (by rw [Nat.pow_succ];omega) (Nat.dvd_zero _) t
    (symbol (d+1) k g.pad.pairs) (by intro r p e;simp [symbol,e])
  rw [←a,prior]
  clear a
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fuse,fuse,ih (by omega),symbol,symbol,g.padded (by omega)]

theorem Group.delivers (g : Group d) (l : i≤2^d) (t : k≤d+1) :
    (machine.walk true true (prior (d+1) k g.pairs i)).2=prior (d+1) (k+1) g.pairs i := by
  rw [g.partial l (by omega : k≤d+2),g.partial l (by omega : k+1≤d+2)]
  exact g.pad.sent (by rw [Nat.pow_succ];omega) _

theorem Group.routing (g : Group d) (l : k≤d+1) (e : g.pairs[i]?=some p) :
    let s := machine.walk true true (prior (d+1) k g.pairs i)
    (machine.walk true s.1 (part (d+1) i k p)).2=part (d+1) i (k+1) p := by
  have u := (List.getElem?_eq_some_iff.mp e).choose
  rw [g.count] at u
  have a := g.delivers (i:=i+1) u l
  have b := g.delivers (i:=i) (by omega) l
  rw [prior,fuse,prior,fuse,symbol,symbol,e,Option.getD_some,Weave.Machine.append] at a
  dsimp only at a
  rw [show (machine.walk true true (fuse (symbol (d+1) k g.pairs) i)).2=
      fuse (symbol (d+1) (k+1) g.pairs) i from b] at a
  exact List.append_cancel_left a

theorem Group.full (g : Group d) (l : k≤d+1) :
    prior (d+1) k g.pairs g.pairs.length=g.frame k := by
  rw [g.count]
  induction k with
  | zero =>
    rw [Group.frame,←show g.heads.length=2^d by simp [Group.heads],prior]
    apply TrackBrake.direct
    intro i a e
    have t : g.pairs[i]?=some (a,g.bit) := by rw [Group.pairs,List.getElem?_map,e];rfl
    rw [symbol,t];rfl
  | succ k ih =>
    rw [←g.delivers (Nat.le_refl _) (by omega),ih (by omega),one g k (by omega)]

end Rule30.TrackGraft
