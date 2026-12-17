import Rule30.TrackGraftHalf

/-! For every assignment of the free letters the low group ends
in a singleton, then empties. A high group regenerates the same
nonempty 01 power for every subsequent source turn. -/
namespace Rule30.TrackGraft
open DoubleRelay.Bobbin
set_option Elab.async false

variable {d k : Nat}

theorem Group.initial (g : Group d) : unpack g.pairs=g.frame 0 := by
  rw [unpack,pairs,List.flatMap_map,frame];rfl

theorem Group.stride (g : Group d) (l : k≤d+1) :
    machine.state (true,unpack g.pairs) k=(true,g.frame k) := by
  induction k with
  | zero => rw [g.initial];rfl
  | succ k ih =>
    rw [Weave.Machine.state,ih (by omega)]
    exact one g k (by omega)

theorem Group.alive (g : Group d) (b : g.bit=true) (k : Nat) :
    machine.state (true,unpack g.pairs) (k+1)=(true,copies (2^d) payload) := by
  induction k with
  | zero => rw [g.stride (by omega),frame,b];rfl
  | succ k ih => rw [Weave.Machine.state,ih];exact regenerate _

theorem Group.final (g : Group d) :
    machine.state (true,unpack g.pairs) (d+2)=
      if g.bit then (true,copies (2^d) payload) else (false,[]) := by
  rw [Weave.Machine.state,g.stride (by omega),frame,Nat.sub_self]
  split
  · exact regenerate _
  rfl

theorem Group.halts (g : Group d) : Halts CTS.next CTS.halted (input g.pairs) ↔ g.bit=false := by
  change Weave.Stops machine.compile (true,unpack g.pairs) ↔ _
  rw [Weave.Machine.terminal]
  constructor
  · rintro ⟨n,h⟩
    cases q : g.bit with
    | false => rfl
    | true =>
      have a := g.alive q n
      rw [Weave.Machine.state,Weave.Machine.turn,h,Weave.Machine.walk,Prod.mk.injEq] at a
      obtain ⟨m,l⟩ : ∃m,2^d=m+1 := ⟨2^d-1,by have := Nat.two_pow_pos d;omega⟩
      rw [l,copies,List.replicate_succ,List.flatten_cons,payload,List.cons_append] at a
      have r := a.2
      contradiction
  intro h
  exact ⟨d+2,by rw [g.final,h];rfl⟩

theorem Group.even_source (g : Group d) (l : k≤d+2) :
    (Code.epoch (input g.pairs) (2*k)).tape=
      (prior (d+1) k g.pairs g.pairs.length).flatMap (code false) := by
  rw [input,table,Weave.at_round,Weave.Machine.simulated]
  by_cases h : k=0
  · rw [g.full (by omega),g.stride (by omega)];rfl
  obtain ⟨r,rfl⟩ : ∃r,k=r+1 := ⟨k-1,by omega⟩
  rw [Weave.Machine.state,g.stride (by omega),←g.delivers (by rw [g.count];omega) (by omega),
    g.full (by omega)]
  rfl

theorem Group.odd_source (g : Group d) (l : k≤d+1) :
    (Code.epoch (input g.pairs) (2*k+1)).tape=
      (prior (d+1) k g.pairs g.pairs.length).flatMap (code true) := by
  rw [g.full l,input,table,Code.epoch,Weave.at_round,Weave.Machine.simulated,
    g.stride l,Weave.first]
  exact middle _

end Rule30.TrackGraft
