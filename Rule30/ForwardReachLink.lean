import Rule30.ForwardReachFront
import Rule30.ForwardReachTable

/-!
A link from ray f−29 to two pairs following the marker at d. The
command crosses the empty interval before making its first choice.
All dates and both orders of the two pairs are fixed by f and d.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall

structure Link where
  f : Nat
  d : Nat
  deriving DecidableEq, Repr

def Link.tap (l : Link) := l.f-29

def Link.command (l : Link) (x : Tape) := x l.tap

def Link.flight (l : Link) := (l.d-l.f-1)/2

def Link.code (l : Link) : Fin 32 :=
  ⟨(l.d-l.f)%2*16+l.flight%16,by omega⟩

def Link.schedule (l : Link) := plan l.code

def Link.load (l : Link) := l.flight+l.schedule.load

def Link.write (l : Link) := l.flight+l.schedule.write

def Link.use (l : Link) := l.flight+l.schedule.use

def Link.input (l : Link) (x : Tape) := l.schedule.input (cells x l.d)

def Link.output (l : Link) (x : Tape) := l.schedule.output (cells x l.d)

structure Armed (x : Tape) (l : Link) : Prop where
  space : 29≤l.f
  range : l.f+12802≤l.d
  empty : Blank x l.f l.d
  marker : x l.d=true
  ready : ∃ w, Leading x l.f w ∧ Warm w (l.command x)

variable {x y : Tape} {l : Link}

theorem Link.bounds (l : Link) :
    l.schedule.load<l.schedule.write ∧ l.schedule.write<l.schedule.use ∧
    l.schedule.use≤2129 := by
  obtain ⟨a,b,c,_⟩ := verified l.code
  exact ⟨a,b,c⟩

theorem Link.dates (l : Link) : l.load<l.write ∧ l.write<l.use ∧ l.use≤l.d+2129 := by
  obtain ⟨a,b,c⟩ := l.bounds
  unfold load write use flight
  omega

theorem Armed.copy (a : Armed x l) (e : Through y x l.d) : Armed y l := by
  have := a.range
  obtain ⟨w,h,v⟩ := a.ready
  refine ⟨a.space,a.range,?_,(e _ (by omega)).trans a.marker,w,h.copy (e.short (by omega)),?_⟩
  · intro i b c
    rw [e i (by omega),a.empty i b c]
  · rw [Link.command,e _ (by unfold Link.tap;omega)]
    exact v

theorem Armed.change (a : Armed x l) :
    Armed (flipSite x l.tap) l ∧ l.command (flipSite x l.tap)=(!l.command x) ∧
    Beyond (flipSite x l.tap) x l.f := by
  have := a.range
  have b : Beyond (flipSite x l.tap) x l.f := by
    intro i h
    rw [flipSite,if_neg (by unfold Link.tap;omega)]
  have c : l.command (flipSite x l.tap)=(!l.command x) := by simp [Link.command,flipSite]
  obtain ⟨w,h,v⟩ := a.ready
  refine ⟨⟨a.space,a.range,?_,(b _ (by omega)).trans a.marker,_,h.flip a.space,?_⟩,c,b⟩
  · intro i p q
    rw [b i p,a.empty i p q]
  · rw [c]
    exact changed v

theorem Armed.arrival (a : Armed x l) :
    6400≤l.flight ∧ l.f+2*l.flight<l.d ∧
    l.d-(l.f+2*l.flight)=2-l.code.val/16 ∧ l.flight%16=l.code.val%16 := by
  have := a.range
  unfold Link.code Link.flight
  dsimp only
  rcases (show (l.d-l.f)%2=0 ∨ (l.d-l.f)%2=1 by omega) with eq|eq <;> rw [eq] <;> omega

theorem Armed.cone (a : Armed x l) :
    Cone (steps x l.flight) l.d (driver l.code (l.command x)) 4260 := by
  obtain ⟨w,h,v⟩ := a.ready
  obtain ⟨b,c,g,u⟩ := a.arrival
  have r := a.empty.carry h l.flight c
  rw [settled v.2.1 _ b,show wave (delay (l.command x)+l.flight)=
      wave (delay (l.command x)+l.code.val%16) by
        unfold wave
        exact congrArg (flow origin) (by omega)] at r
  have := a.range
  have := l.code.isLt
  intro i hi
  rw [driver,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases z : i=0
  · subst i
    simp [a.empty.marker a.marker _ c]
  have one : (1:Nat).testBit i=false := by
    have := Nat.lt_two_pow_self (n:=i)
    exact Nat.testBit_lt_two_pow (by omega)
  rw [one,Bool.or_false]
  by_cases k : i≥2-l.code.val/16
  · rw [decide_eq_true k,Bool.true_and,
      ←r.bit _ (by unfold depth;omega) (by omega)]
    congr 1
    omega
  rw [decide_eq_false k,Bool.false_and]
  exact a.empty.time _ _ (by omega) (by omega)

theorem Armed.observe (a : Armed x l) (t : Nat) (u : t≤2129) :
    cells (steps x (l.flight+t)) l.d=
      sample (driver l.code (l.command x)) (cells (steps x l.flight) l.d).index t := by
  have := a.range
  rw [steps_add]
  exact a.cone.observe (by omega) (by omega) t (by omega)

theorem Armed.load (a : Armed x l) :
    l.input (steps x l.load)=atLoad l.code (l.command x)
      (cells (steps x l.flight) l.d).index := by
  obtain ⟨b,c,d⟩ := l.bounds
  rw [Link.input,Link.load,a.observe _ (by omega)]
  rfl

/-- The first pair is arbitrary and the tap selects exactly one of its sites. -/
theorem Armed.select (a : Armed x l) :
    l.input (steps x l.write)=(l.input (steps x l.load)).toggle (l.command x) := by
  obtain ⟨b,c,d⟩ := l.bounds
  rw [a.load,Link.input,Link.write,a.observe _ (by omega)]
  exact (((verified l.code).2.2.2 _).2 _).1

/-- Everything following the marker may be replaced at the write.
This includes the just-written site, its partner and both new targets. -/
theorem Armed.relay (a : Armed x l) (e : Through y (steps x l.write) l.d) :
    l.output (steps y (l.use-l.write))=
      (l.output y).toggle ((l.input y).get (l.command x)) := by
  obtain ⟨b,c,d⟩ := l.bounds
  have := a.range
  rw [Link.write,steps_add] at e
  have g := (a.cone.time (by omega) l.schedule.write).subst e
  rw [Link.output,g.observe (by omega) (by omega) _ (by unfold Link.use Link.write;omega),
    show l.use-l.write=l.schedule.use-l.schedule.write by unfold Link.use Link.write;omega]
  have u := (((verified l.code).2.2.2 (cells y l.d).index).2 (l.command x)).2
  rw [decode] at u
  exact u

theorem Armed.use (a : Armed x l) :
    l.output (steps x l.use)=(l.output (steps x l.write)).toggle
      ((l.input (steps x l.write)).get (l.command x)) := by
  have e := a.relay (y:=steps x l.write) (fun _ _ => rfl)
  rw [←steps_add,Nat.add_sub_of_le (Nat.le_of_lt l.dates.2.1)] at e
  exact e

/-- Changing the command does not alter either loaded bit. -/
theorem Armed.same_load (a : Armed x l) :
    l.input (steps (flipSite x l.tap) l.load)=l.input (steps x l.load) := by
  obtain ⟨a',v,b⟩ := a.change
  have := a.arrival.2.1
  have eq : cells (steps (flipSite x l.tap) l.flight) l.d=cells (steps x l.flight) l.d := by
    rw [cells,cells,b.time _ (l.d+1) (by omega),b.time _ (l.d+2) (by omega),
      b.time _ (l.d+3) (by omega),b.time _ (l.d+4) (by omega)]
  rw [a'.load,a.load,v,eq]
  have z := ((verified l.code).2.2.2 (cells (steps x l.flight) l.d).index).1
  cases l.command x
  · exact z
  · exact z.symm

theorem Armed.reverse (a : Armed x l) :
    l.input (steps (flipSite x l.tap) l.write)=
      (l.input (steps x l.load)).toggle (!l.command x) := by
  rw [a.change.1.select,a.change.2.1,a.same_load]

end Rule30.ForwardReach
