import Rule30.DoubleTapeProbeRecur

/-! A debit trace needs only as many lower cells as its duration.
Transfer *all* of the physical evidence, including the full operand
write, from an infinite continuation to the finite command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
open Two.Feedback Routing.Op Five.Written
set_option Elab.async false
set_option maxRecDepth 5000

def Above (x y : Row) (w : Nat) := ∀ j≥(-2-(w:Int)), x j=y j
namespace Above

variable {x y z : Row} {w k t c n b : Nat} {q : State}

theorem less (a : Above x y w) (h : k≤w) : Above x y k := fun _ _ => a _ (by omega)

theorem after (a : Above x y w) (t : Nat) (h : c+k≤w) :
    Above (Five.Guarded.after x t c) (Five.Guarded.after y t c) k := by
  intro j lo
  rw [Five.Guarded.after,Five.Guarded.after,shift,shift]
  exact Ruler.same a _ _ (by omega)

theorem evolve (a : Above x y w) (h : t+k≤w) :
    Above (run x t) (run y t) k := by
  rw [Cards.run_after,Cards.run_after]
  exact a.after _ h

theorem mode (a : Above x y w) (h : Mode y q) : Mode x q :=
  h.copy (fun _ _ => a _ (by omega))

theorem has (a : Above x y w) (h : Rule30.Packet.Has y 0 n b) :
    Rule30.Packet.Has x 0 n b := fun i hi => (h i hi).trans (a _ (by omega)).symm

theorem loaded {u : Operand} (a : Above x y w) (room : u.debit.cells≤w)
    (left : LeftEq y (u.load z)) (g : y 1=true) :
    Five.Rearm.Loaded (Five.Rearm.align x u.debit) u.debit := by
  apply Five.Rearm.present
  · intro j lo hi
    have sz := Five.Rearm.width u.debit
    rw [Five.Rearm.align,shift,a _ (by omega),left _ (by omega),Operand.load,
      Five.Rearm.tile,shift,show j+ -Five.Rearm.pin u.debit.count+Five.Rearm.pin u.debit.count=j by omega]
    exact Five.FromRay.high _ _ _ _ _ lo
  rw [Five.Rearm.align,shift,show Five.Rearm.pin u.debit.count+1+ -Five.Rearm.pin u.debit.count=1 by omega,
    a _ (by omega),g]

theorem operand {u : Operand} (a : Above x y w) (room : u.debit.cells+57≤w)
    (left : LeftEq y (u.load z)) (g : y 1=true) (h : u.Trace y) : u.Trace x := by
  have l := a.loaded (u:=u) (by omega) left g
  have r : Above (u.returnRow x) (u.returnRow y) 57 :=
    a.after u.debit.ticks room
  have v : Above (u.register x) (u.register y) 0 := by
    rw [Operand.register,Operand.register,Cards.recurrent_after,Cards.recurrent_after]
    exact r.after _ (by decide)
  have e : u.returnRow x 0=Packet.wrap (u.state (x 0)) := by
    rw [r _ (by omega),a _ (by omega),h.borrow]
  refine ⟨l.step,Operand.raw_packet l,e,?_,?_⟩
  · have m := Five.Stationary.write l.step
    change _=u.debit.a+Five.Stationary.base u.debit*(u.returnRow x 0).toNat at m
    rw [e] at m
    refine u.divide (x 0) (Five.Stationary.value u.debit x) (4^(u.k+2)) (Nat.lt_of_lt_of_le u.small
      (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    rw [←Nat.pow_succ]
    exact m
  rw [a 0 (by omega)]
  exact v.has h.packet

theorem debit {d : Debit} (a : Above x y d.period) (l : Down y (d.make z))
    (h : d.Trace y q) : d.Trace x q := by
  obtain ⟨_,_,_,_,g,left⟩ := Debit.released l h.trit
  have sz := d.costs.2
  have p : Above (Cards.port x 3) (Cards.port y 3) (d.period-59) := by
    rw [Cards.port.at39,Cards.port.at39]
    exact a.after _ (by omega)
  have v : Above (d.decided x) (d.decided y) (d.period-59-19*d.program.cost) := by
    rw [Debit.decided,Debit.decided,Cards.recurrent_after,Cards.recurrent_after]
    exact p.after _ (by omega)
  have s : Above (d.issued x) (d.issued y) (d.period-59-19*d.program.cost-190) := by
    rw [Debit.issued,Debit.issued,Pass.issued_at,Pass.issued_at]
    exact v.after _ (by omega)
  have r : Above (d.launch x) (d.launch y) (d.number.debit.cells+57) :=
    s.after d.pad (c:=2*d.pad) (by omega)
  have k := r.operand (u:=d.number) (Nat.le_refl _) left g h.arithmetic
  refine ⟨a.mode h.trit,p.has h.expanded,v.has h.decision,?_,?_,k,?_,
    (a.evolve (k:=0) (by omega)).mode h.output⟩
  · exact (s 0 (by omega)).trans h.command
  · rw [r _ (by omega),s _ (by omega),h.trigger]
  have e := k.packet
  rw [show d.launch x 0=d.choose q from (r _ (by omega)).trans (h.trigger.trans h.command)] at e
  exact e

theorem mark {r : Register} (a : Above x y r.period) : r.mark x=r.mark y :=
  a.evolve (k:=0) (t:=r.period-612) (by omega) 78 (by omega)

theorem register {r : Register} {s v : Bool}
    (a : Above x y r.period) (l : Down y ((r.cmd s).make z))
    (h : r.Written s y v) : r.Written s x v := by
  have d := a.debit (d:=r.cmd s) l h.trace
  have g : (r.cmd s).launch x 0=(!v) := d.trigger.trans (d.command.trans (Register.choose ..))
  have m : (r.cmd s).number.returnRow ((r.cmd s).launch x) 0=r.mark x := by
    rw [Debit.address,shift,Int.zero_add]
    rfl
  refine ⟨d,g,a.mark.trans h.flag,?_,?_⟩
  · have t := Five.Stationary.write d.arithmetic.arithmetic
    change r.out s x+(!((r.cmd s).launch x 0)).toNat=(r.cmd s).number.packed+
      r.size*((r.cmd s).number.returnRow ((r.cmd s).launch x) 0).toNat at t
    rw [m,g,Bool.not_not,Operand.packed] at t
    change _=r.value+4^(r.k+2)*0+_ at t
    rwa [Nat.mul_zero,Nat.add_zero] at t
  rw [a.mark]
  exact (a.evolve (k:=0) (by omega)).mode h.trit

theorem pair {r : Registers} {v : Bool} (a : Above x y r.period)
    (l : Down y (r.make z)) (h : Mode y (state v)) : r.Trace x v := by
  obtain ⟨f,g⟩ := Register.send (r:=r.a) (z:=false) (y:=(r.b.cmd true).make z) l h
  have j := (Register.send (r:=r.b) (z:=true) g f.trit).1
  have lo := a.less (k:=r.a.period) (by unfold Registers.period;omega)
  have hi := a.evolve (k:=r.b.period) (t:=r.a.period) (Nat.le_refl _)
  have u := lo.register (z:=(r.b.cmd true).make z) l f
  have b := hi.register g j
  rw [←lo.mark] at b
  refine ⟨u,b,?_,?_,?_⟩
  · rw [Registers.flag,b.flag,u.flag];rfl
  · have t := congrArg (fun k => r.a.size*k) b.balance
    simp only [Nat.mul_add,←Nat.mul_assoc] at t
    unfold Registers.after Registers.before Registers.flag
    have := u.balance
    omega
  rw [Registers.period,run_add]
  exact b.trit

end Above
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
