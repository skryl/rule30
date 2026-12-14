import Rule30.ForwardCarryTable

/-!
At launch the four free sites are preceded by zeros up to the old
controller. The first one is still exactly the original bit at load.
The written bit selects the relay, which leaves that bit in place.
-/
namespace Rule30.ForwardCarry
open RingScan ForwardReach
open ForwardWall (Through flipSite)

structure Gate where
  d : Nat
  deriving DecidableEq, Repr

def Gate.path (g : Gate) : Link := ⟨37,g.d⟩

def Gate.load (g : Gate) := g.path.flight

def Gate.plan (g : Gate) := schedule g.path.code

def Gate.write (g : Gate) := g.load+g.plan.write

def Gate.use (g : Gate) := g.load+g.plan.use

def Gate.site (g : Gate) := g.d+1

def Gate.read (g : Gate) (x : Tape) := cells x g.d

def Gate.output (g : Gate) (x : Tape) := g.plan.secondary (g.read x)

structure Launch (x : Tape) (g : Gate) (y q : Bool) : Prop where
  range : 12839≤g.d
  header : Through x (program y q) g.d

variable {x z : Tape} {g : Gate} {y q : Bool}

theorem Gate.bounds (g : Gate) :
    0<g.plan.write ∧ g.plan.write<g.plan.use ∧ g.plan.use≤1675 := by
  obtain ⟨a,b,c,_⟩ := verified g.path.code
  exact ⟨a,b,c⟩

theorem Gate.order (g : Gate) : g.load<g.write ∧ g.write<g.use ∧ g.use≤g.load+1675 := by
  have := g.bounds
  unfold write use
  omega

theorem Launch.command (a : Launch x g y q) : x 8=q := by
  rw [a.header 8 (by have := a.range;omega)]
  exact (program_loaded y q).command

theorem Launch.copy (a : Launch x g y q) (b : Through z x g.d) : Launch z g y q :=
  ⟨a.range,fun i h => (b i h).trans (a.header i h)⟩

theorem Launch.blank (a : Launch x g y q) : Blank x 37 (g.d+1) := by
  intro i h b
  rw [a.header i (by omega),program,if_neg (by omega)]

theorem Launch.arrival (a : Launch x g y q) :
    6400≤g.load ∧ 37+2*g.load<g.d ∧
    g.d-(37+2*g.load)=2-g.path.code.val/16 ∧ g.load%16=g.path.code.val%16 := by
  have := a.range
  dsimp only [Gate.load,Link.code,Link.flight,Gate.path]
  rcases (show (g.d-37)%2=0 ∨ (g.d-37)%2=1 by omega) with h|h <;> rw [h] <;> omega

theorem Launch.first (a : Launch x g y q) : (g.read (steps x g.load)).a=x g.site := by
  have h (t : Nat) (b : 37+2*t<g.d) : steps x t (g.d+1)=x (g.d+1) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have f : steps x t (g.d-1+2)=x (g.d-1+2) := by
        rw [show g.d-1+2=g.d+1 by omega]
        exact ih (by omega)
      rw [steps,show g.d+1=(g.d-1)+2 by omega,push,f,
        a.blank.time t (g.d-1+1) (by omega) (by omega),
        a.blank.time t (g.d-1) (by omega) (by omega),Bool.false_or,Bool.xor_false]
  exact h _ a.arrival.2.1

theorem Launch.cone (a : Launch x g y q) :
    Cone (steps x g.load) g.d (driver g.path.code q) 4260 := by
  obtain ⟨b,c,v,u⟩ := a.arrival
  have h := (program_leads y q).copy (a.header.short (by omega))
  have r := a.blank.carry h g.load (by omega)
  rw [settled (launch_warm y q).2.1 _ b,show wave (delay q+g.load)=
      wave (delay q+g.path.code.val%16) by
        unfold wave
        exact congrArg (flow origin) (by omega)] at r
  have := a.range
  intro i hi
  rw [driver,Nat.testBit_shiftLeft]
  by_cases k : i≥2-g.path.code.val/16
  · rw [decide_eq_true k,Bool.true_and,
      ←r.bit _ (by unfold depth;omega) (by omega)]
    congr 1
    omega
  rw [decide_eq_false k,Bool.false_and]
  exact a.blank.time _ _ (by omega) (by omega)

theorem Launch.select (a : Launch x g y q) :
    primary (g.read (steps x g.write))=(primary (g.read (steps x g.load))).toggle q := by
  have := a.range
  have := g.bounds
  have eq := (verified g.path.code).2.2.2 (cells (steps x g.load) g.d).index
  have h := eq.1 q
  rw [decode] at h
  rw [Gate.write,steps_add,Gate.read,a.cone.observe (by omega) (by omega) _ (by omega)]
  exact h

theorem Launch.continue (a : Launch x g y true) (b : Through z (steps x g.write) g.d) :
    g.read (steps z (g.use-g.write))=g.plan.act (g.read z) := by
  have := a.range
  have := g.bounds
  rw [Gate.write,steps_add] at b
  have r := (a.cone.time (by omega) g.plan.write).subst b
  rw [Gate.read,r.observe (by omega) (by omega) _ (by unfold Gate.use Gate.write;omega),
    show g.use-g.write=g.plan.use-g.plan.write by unfold Gate.use Gate.write;omega]
  have h := ((verified g.path.code).2.2.2 (cells z g.d).index).2
  rw [decode] at h
  exact h

theorem Launch.relay (a : Launch x g y true) :
    g.read (steps x g.use)=g.plan.act (g.read (steps x g.write)) := by
  have h := a.continue (z:=steps x g.write) (fun _ _ => rfl)
  rw [←steps_add,Nat.add_sub_of_le (Nat.le_of_lt g.order.2.1)] at h
  exact h

theorem Launch.written (a : Launch x g y true) :
    (g.read (steps x g.write)).a=(!x g.site) ∧
    (g.read (steps x g.write)).b=(g.read (steps x g.load)).b := by
  have h := a.select
  have e := congrArg Pair.left h
  have f := congrArg Pair.right h
  simp only [primary,Pair.toggle,Bool.xor_true,Bool.not_true,Bool.xor_false] at e f
  rw [a.first] at e
  exact ⟨e,f⟩

theorem program_flip (y q : Bool) :
    flipSite (program y q) 8=program y (!q) := by
  have h : launchWord y (!q)=change (launchWord y q) := by
    cases y <;> cases q <;> decide +kernel
  funext i
  by_cases c : i=8
  · subst i
    rw [flipSite,if_pos rfl,(program_loaded y q).command,(program_loaded y (!q)).command]
  rw [flipSite,if_neg c,program,program,h,ForwardReach.change,Nat.testBit_xor,Nat.testBit_two_pow,
    decide_eq_false (by omega : ¬29=37-i),Bool.xor_false]

theorem Launch.exchange (a : Launch x g y q) : Launch (flipSite x 8) g y (!q) := by
  refine ⟨a.range,?_⟩
  rw [←program_flip y q]
  intro i h
  rw [flipSite,flipSite,a.header i h]

theorem Launch.same_load (a : Launch x g y q) :
    g.read (steps (flipSite x 8) g.load)=g.read (steps x g.load) := by
  have b : Beyond (flipSite x 8) x 37 := fun i h => by rw [flipSite,if_neg (by omega)]
  have := a.arrival.2.1
  rw [Gate.read,Gate.read,cells,cells,b.time _ (g.d+1) (by omega),
    b.time _ (g.d+2) (by omega),b.time _ (g.d+3) (by omega),
    b.time _ (g.d+4) (by omega)]

theorem Launch.reverse (a : Launch x g y q) :
    primary (g.read (steps (flipSite x 8) g.write))=
      (primary (g.read (steps x g.write))).reverse := by
  rw [a.exchange.select,a.select,a.same_load,Pair.opposite]

end Rule30.ForwardCarry
