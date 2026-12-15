import Rule30.DoubleTapeProbeSweepRoute

/-! The head replaces the whole-strip calibration observer. Its
extra travel consumes whole periods at the enlarged precision,
which preserves each result in spite of the longer itinerary.
Instructions use one reader, external timers and no pin changes. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

variable {Q : Type} {u : Control Q} {c : Two.Config Q} {s : Store}
  {w x y B : Nat}

def later (s : Store) (d : Nat) := put s (advance s.mem d)

theorem later.holds (h : Holds s x y) (l : size s≤w) (m : Nat) :
    Holds (later s (radix w*m)) x y := by
  refine ⟨h.valid.after _,h.small,h.short,?_⟩
  change value (advance s.mem (radix w*m)) (size s)=x+base s*y
  have e : radix w=radix (size s)*2^(w-size s) := by
    rw [←blocks,show size s+(w-size s)=w by omega]
  rw [e,Nat.mul_assoc,value,h.valid.same,h.valid.repeat]
  exact h.total

def act (p : Q → Two.Instr Q) (u : Control Q) : Control Q :=
  let i := p u.pc
  let result := issue u.pc u.data i
  ⟨result.pc,advance u.data.mem (result.delay+overhead u.data),result.k,result.l⟩

theorem act.correct (a : Origin u.data.mem) (p : Q → Two.Instr Q) :
    act p u=⟨(Pass.act p u).pc,later (Pass.act p u).data (overhead u.data)⟩ ∧
    size (Pass.act p u).data≤size u.data+1 := by
  let i := p u.pc
  have g : (issue u.pc u.data i).k+(issue u.pc u.data i).l≤size u.data+1 :=
    (route.lower u.pc u.data _ i).2
  rw [issue.correct a] at g
  refine ⟨?_,g⟩
  simp only [Sweep.act,issue.correct a,Pass.act,later,put,
    Pass.passage a.valid a.pin,advance.add]

theorem transfer (a : Origin u.data.mem) (r : Within u c B) (p : Q → Two.Instr Q) :
    Within (act p u) (Two.step p c) (B+1) := by
  obtain ⟨e,b⟩ := act.correct a p
  have h := Pass.transfer r.spec a.pin p
  rw [e]
  exact ⟨⟨h.1,later.holds h.2 b _⟩,r.sized.step p,Pass.limit r (p u.pc)⟩

def execute (p : Q → Two.Instr Q) (c : Two.Config Q) :=
  iterateSource (act p) (encode c)

def date (p : Q → Two.Instr Q) (c : Two.Config Q) : Nat → Nat
  | 0 => Pass.beginAt c
  | n+1 =>
    let u := execute p c n
    date p c n+duration u.pc u.data (p u.pc)

theorem invariant (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    Within (execute p c n) (iterateSource (Two.step p) c n) (c.x+c.y+n) ∧
    (execute p c n).data.mem=Mirror.start (date p c n) := by
  induction n with
  | zero => exact ⟨Within.ready c,rfl⟩
  | succ n ih =>
    let u := execute p c n
    rw [show execute p c (n+1)=act p u from successor ..,successor,
      show c.x+c.y+n.succ=c.x+c.y+n+1 from rfl]
    refine ⟨transfer ⟨_,ih.2⟩ ih.1 p,?_⟩
    change advance u.data.mem (duration u.pc u.data (p u.pc))=_
    rw [date,Mirror.start,advance.add]
    exact congrArg (fun z => advance z (duration u.pc u.data (p u.pc))) ih.2

theorem simulate (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let u := execute p c n
    let v := iterateSource (Two.step p) c n
    let t := 256*date p c n
    Matches u v ∧
    (∀ j : Int, u.data.mem.cells j=run (init true).cells t (j+t)) ∧
    (isXZero u.data=true ↔ v.x=0) ∧ (isYZero u.data=true ↔ v.y=0) ∧
    (p u.pc=.halt ↔ Two.stopped p v) := by
  have g := invariant p c n
  have h := g.1.spec
  dsimp only
  refine ⟨h,?_,h.2.xzero,h.2.yzero,by rw [h.1];rfl⟩
  intro j
  rw [g.2]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
