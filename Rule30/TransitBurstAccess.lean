import Rule30.TransitBurstMachine

/-!
A physical four-ray test selects the pulse reaching the high register.
On a rising command the same incoming scan writes V and the first high
digit. Both outputs are present at tick two and are the literal inputs
of the next operation. The second output decides whether the scan goes
on to the next address.
-/
namespace Rule30.Transit.Burst
open Ruler (frame add origin)
open HeadContact (Train Reaches Stops Clear probe write digit)

def Pulse (x : Row) (s : Int) (k : Nat) := x s=true ∧ Reaches x s k
def route (x : Row) : Int := if x 3 && x 2 then 1 else 3

namespace Port
variable (p : Port)

theorem physical : p.engine.distance 0=4 := by
  have h := p.strip 8
  rw [Cache.turn] at h
  have d := h.marker.mpr p.rising
  have b : Stops (frame p.engine.seed 1024) p.engine.site 4 := by
    apply (HeadContact.stops_iff d.1 (by decide : 0<4)).mpr
    refine ⟨(HeadContact.reaches_iff d.1).mp d.2,?_⟩
    change frame p.engine.seed (128*8) (p.engine.site-↑(4:Nat))=true
    rw [show p.engine.site-↑(4:Nat)= -↑p.anchor.addr by
      change p.anchor.head-↑(4:Nat)=_
      unfold head
      omega]
    exact (h.memory p.rising).1
  exact Stops.unique (p.engine.bounds 0).1 (by decide) (p.engine.stop 0 0) b

theorem first : p.engine.ray 0= -↑p.addr := by
  rw [Train.ray,physical,front,head];omega

theorem next_address (i : Nat) : 4≤p.engine.distance i := by
  rw [← p.physical]
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => exact Nat.le_of_lt (p.engine.increasing (by omega))

end Port

namespace Cache.Ready
variable {c : Cache} {x : Row} (h : c.Ready x)
include h

theorem fixed : Pulse x c.p.head 4 ↔ c.p.carry=true := h.marker

theorem selected (a : c.p.carry=true) : route x=c.p.head := by
  have d : x 3=c.p.d := congrArg Port.d h.live.observed
  have e : x 2=c.p.e := congrArg Port.e h.live.observed
  have u : c.p.d=true := by simp [Port.carry,Port.command] at a;exact a.1.1
  rw [route,d,e,u,Bool.true_and,c.p.route a]

/-- A choice based only on D and E gives the same test even when the
address of the high register is unknown. -/
theorem local_test : Pulse x (route x) 4 ↔ c.p.carry=true := by
  have d : x 3=c.p.d := congrArg Port.d h.live.observed
  have e : x 2=c.p.e := congrArg Port.e h.live.observed
  have q : x 1=c.p.q := congrArg Port.q h.live.observed
  have v : x 0=c.p.v := congrArg Port.v h.live.observed
  constructor
  · rintro ⟨p,t⟩
    have z := (HeadContact.reaches_iff p).mp t
    rw [route,d,e] at p z
    rw [Port.carry,Port.command,← q,← v]
    cases u : c.p.d <;> cases w : c.p.e <;> simp [u,w] at p z ⊢
    · rw [d,u] at p;contradiction
    · rw [d,u] at p;contradiction
    · exact ⟨z 1 (by decide) (by decide),z 0 (by decide) (by decide)⟩
    exact ⟨p,z 0 (by decide) (by decide)⟩
  intro a
  rw [h.selected a]
  exact h.fixed.mpr a

theorem crossing (a : c.p.carry=true) :
    let s := c.p.head
    let j := -↑c.p.addr
    write x s s.toNat=frame x 2 0 ∧ frame x 2 0=frame x 128 0 ∧
      write x s 4=frame x 2 j ∧ frame x 2 j=frame x 128 j ∧
      probe x s 4= !c.b ∧ frame x 2 j=c.b := by
  obtain ⟨d,u⟩ := h.fixed.mpr a
  have r := (HeadContact.reaches_iff d).mp u
  obtain ⟨o,y⟩ := h.memory a
  have b : c.p.v=false := by simp [Port.carry] at a;exact a.2
  have q : c.p.command=true := by simp [Port.carry] at a;exact a.1
  have v : x 0=false := (congrArg Port.v h.live.observed).trans b
  have t : frame x 2 0=true := by rw [h.live.bit,b,q];rfl
  have z := congrArg Port.v (h.live.result.trans (retained c.p x h.live).2.2.1.symm)
  simp only [data,read] at z
  have k : c.p.head=1 ∨ c.p.head=3 := by rw [c.p.route a];split <;> simp
  have g : c.p.head-↑c.p.head.toNat=0 := by omega
  have w := (r.short (show c.p.head.toNat≤4 by omega)).complement d (by omega)
  rw [g,v] at w
  have l : c.p.head-↑(4:Nat)= -↑c.p.addr := by unfold Port.head;omega
  have m := r.complement d (by decide : 0<4)
  have e := r.read d (by decide : 0<4)
  rw [l,o,Bool.not_not] at m
  rw [l,o] at e
  have u : write x c.p.head 4=frame x 2 (-↑c.p.addr) := by rw [write,l]
  have f := u.symm.trans m
  exact ⟨w.trans t.symm,z,u,f.trans y.symm,e,f⟩

end Cache.Ready

namespace State
variable (x : State)

theorem rise : (x.seed 0=false ∧ frame x.seed 2 0=true) ↔ x.p.carry=true := by
  have h : x.seed 0=x.p.v := congrArg Port.v x.literal.1
  have q : frame x.seed 2 0=(x.p.v ^^ x.p.command) := congrArg Port.v x.written
  rw [h,q,Port.carry]
  cases x.p.command <;> cases x.p.v <;> decide

theorem access (i : Nat) : Pulse x.seed (route x.seed) (x.p.engine.distance i) ↔
    x.p.carry=true ∧ 2^i ∣ x.high+1 := by
  have t := x.prepare.local_test
  constructor
  · rintro ⟨s,h⟩
    have a : x.p.carry=true := t.mp ⟨s,fun j u l => h _ u
      (Nat.lt_of_lt_of_le l (x.p.next_address i))⟩
    refine ⟨a,?_⟩
    rw [x.prepare.selected a,show x.cache.p.head=x.p.engine.site from x.p.front.symm,
      x.carried a,Train.install] at h
    exact (x.p.engine.scheduled _ _).mp h
  rintro ⟨a,d⟩
  refine ⟨(t.mpr a).1,?_⟩
  rw [x.prepare.selected a,show x.cache.p.head=x.p.engine.site from x.p.front.symm,
      x.carried a,Train.install]
  exact (x.p.engine.scheduled _ _).mpr d

theorem branch (a : x.p.carry=true) :
    let j := -↑x.p.addr
    (Stops x.seed (route x.seed) 4 ↔ frame x.seed 2 j=false) ∧
      (Pulse x.seed (route x.seed) (x.p.engine.distance 1) ↔
        frame x.seed 128 j=true) := by
  obtain ⟨_,_,_,u,v,w⟩ := x.prepare.crossing a
  have t := x.prepare.local_test.mpr a
  have e := x.access 1
  rw [a] at e
  rw [x.prepare.selected a] at t e ⊢
  dsimp only [cache] at u v w t e ⊢
  constructor
  · simp [Stops,t.2,v,w]
  rw [e,← u,w,odd]
  simp
  omega

theorem carried_access {i : Nat} (a : x.p.carry=true)
    (g : Reaches x.seed x.p.head (x.p.engine.distance i)) :
    let k := x.p.engine.distance i
    (probe x.seed x.p.head k= !digit x.high i) ∧
      (write x.seed x.p.head k= !digit x.step.high i) ∧
      (probe (frame x.seed (1024*2^i)) x.p.head k=write x.seed x.p.head k) ∧
      ∀ m, 0<m → m<2^i → ¬Reaches (frame x.seed (1024*m)) x.p.head k := by
  rw [x.carried a] at g ⊢
  rw [← Port.front] at g ⊢
  have h := x.p.engine.visit (n:=x.high) (i:=i) g
  have z := x.p.engine.reuse (n:=x.high+1) (i:=i) g
  simp only [Train.phase_add _ (x.high+1),Port.cycleLength] at z
  rw [show x.step.high=x.high+1 by simp [step,a]]
  exact ⟨h.2.1,h.2.2,z.2⟩

theorem memory (a : x.p.carry=true) :
    ∃ i, Stops x.seed x.p.head (x.p.engine.distance i) ∧
      (∀ j, Reaches x.seed x.p.head (x.p.engine.distance j) ↔ j≤i) ∧
      x.high%2^(i+1)=2^i-1 ∧ x.step.high%2^(i+1)=2^i ∧
      x.high/2^(i+1)=x.step.high/2^(i+1) := by
  rw [x.carried a,show x.step.high=x.high+1 by simp [step,a],← Port.front]
  exact x.p.engine.ripple _

end State
end Rule30.Transit.Burst
