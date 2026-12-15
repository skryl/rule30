import Rule30.DoubleLiveCycleProgram

/-!
A seven-label two-counter program with a continuously watched halt
word. At the first empty Y, the even exit halts. The odd exit
restarts the same two transfers, on the moving window already in
position. Its later tests and increments repeat indefinitely.
-/
namespace Rule30.Two.LiveCycle
open Rotor.Front.Pair.Compass.Growth.Counter
open Double.Live

def Quiet (x : Row) := ∀ t, ¬(detector false).fires (run x t)

theorem Quiet.after {x : Row} (h : Quiet x) (d : Nat) : Quiet (run x d) := by
  intro t
  rw [← run_add]
  exact h _

/-- The live transfer tests on a common pair of raw trains. The
positive half-row is available for the moving continuation. -/
inductive Front (s : Config Transfer.PC) : Row → Prop
  | carry {x y : Row} {b c : Train} {t : Nat}
      (hx : Fits x b c) (hy : Fits y b c)
      (h : Transfer.Rel s (run y t)) : Front s (run x t)

variable {s : Config Transfer.PC} {x : Row}

private theorem west {u v : Row} {b c : Train} (a : Fits u b c) (d : Fits v b c)
    (t : Nat) (j : Int) (g : j≤0) : run u t j=run v t j := by
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j= -↑i := ⟨(-j).toNat,by omega⟩
  rw [a.west_at,d.west_at]

private theorem control {u v : Row} {b c : Train} (a : Fits u b c) (d : Fits v b c)
    (t : Nat) : Transfer.control (run u t)=Transfer.control (run v t) := by
  rw [Transfer.control,Transfer.control,west a d t 0 (by decide),west a d t (-66) (by decide),
    west a d t (-67) (by decide),west a d t (-95) (by decide)]

theorem Front.label (h : Front s x) : Transfer.control x=s.pc := by
  cases h with
  | carry a b g => exact (control a b _).trans (Transfer.label g)

theorem Front.test (h : Front s x) :
    match s.pc with
    | .drain => x (-121)=decide (s.x=0)
    | .back b => x (-121)=(b ^^ decide (0<s.y))
    | _ => True := by
  cases h with
  | carry a b g =>
    rw [west a b _ (-121) (by decide)]
    exact Transfer.live g

theorem Front.halt (h : Front s x) : (detector false).fires x ↔ stopped program (early s) := by
  cases h with
  | carry a b g => rw [a.event,← b.event,Transfer.halt_signal g,finish]

private theorem release {y : Row} (h : Transfer.Rel s y) (a : s.pc≠.grow)
    (b : (step Transfer.program s).pc=.grow) :
    mass s%2=1 ∧ (step Transfer.program s).y=0 := by
  cases h with
  | back i j k l =>
    by_cases z : i+j-k=0
    · simp [step,Transfer.program,z] at b
      have p : k%2=1 := of_decide_eq_true b
      simp only [mass,step,Transfer.program,z,if_true];exact ⟨p,trivial⟩
    simp [step,Transfer.program,z] at b
  | drain i j n l =>
    simp [step,Transfer.program] at b
    split at b <;> contradiction
  | _ => first | contradiction | simp [step,Transfer.program] at b

theorem Front.advance (h : Front s x) (a : s.pc≠.grow) (g : ¬stopped program (early s)) :
    let v := step Transfer.program s
    let d := (Transfer.cue x).2
    0<d ∧ Front v (run x d) ∧ (∀ t<d, ¬(detector false).fires (run x t)) ∧
      mass v=mass s ∧ remain s=d+remain v ∧
      (v.pc=.grow → mass s%2=1 ∧ v.y=0) := by
  have u : ¬stopped Transfer.program s := fun f => g ((finish s).mpr f)
  cases h with
  | @carry w v b c t hx hy p =>
    have e : Transfer.cue (run w t)=Transfer.cue (run v t) := by
      rw [Transfer.cue,Transfer.cue,control hx hy,west hx hy _ (-121) (by decide)]
    obtain ⟨_,d,f,q⟩ := Transfer.advance p u
    obtain ⟨m,r⟩ := spacing p a u
    dsimp only
    rw [e]
    refine ⟨d,?_,?_,m,r,release p a⟩
    · rw [← run_add] at f ⊢
      exact .carry hx hy f
    intro t l
    rw [← run_add,hx.event,← hy.event,run_add]
    exact q t l

def Loaded (s : Config Transfer.PC) (x : Row) :=
  ∃ j r, Ring (mass s) (start (mass s) j) (run x (remain s)) r

inductive Rel : Config Label → Row → Prop
  | first {s : Config Transfer.PC} {x : Row} (a : s.pc≠.grow)
      (h : Front s x) (w : Loaded s x) (q : mass s%2=1 → Quiet x) :
      Rel (early s) x
  | cycle {n : Nat} {p : Stop.Visit} {x : Row} {r : Int} (b : n%2=1)
      (h : Ring n p x r) (q : Quiet x) :
      Rel (late (Stop.report (layout n) 0 p)) x

private theorem stopped_late (s : Config Stop.PC) :
    stopped program (late s) ↔ stopped Stop.program s := by
  obtain ⟨pc,x,y⟩ := s
  cases pc with
  | stop => exact iff_of_true rfl rfl
  | test o p => cases o <;> cases p <;> simp [stopped,program,Stop.program,late,cycling]
  | put o p => cases o <;> cases p <;> simp [stopped,program,Stop.program,late,cycling]

theorem halt_signal {c : Config Label} (h : Rel c x) :
    (detector false).fires x ↔ stopped program c := by
  cases h with
  | first a g _ _ => exact g.halt
  | cycle b g q => exact iff_of_false (q 0) (fun v => g.running ((stopped_late _).mp v))

theorem handoff (a : s.pc≠.grow) (h : Front s x) (w : Loaded s x)
    (q : mass s%2=1 → Quiet x) (g : ¬stopped program (early s)) :
    let d := (Transfer.cue x).2
    0<d ∧ Rel (step program (early s)) (run x d) ∧
    ∀ t<d, ¬(detector false).fires (run x t) := by
  let v := step Transfer.program s
  let d := (Transfer.cue x).2
  obtain ⟨pos,f,quiet,m,u,e⟩ := h.advance a g
  obtain ⟨j,r,p⟩ := w
  rw [project s a]
  refine ⟨pos,?_,quiet⟩
  have w' : Ring (mass v) (start (mass v) j) (run (run x d) (remain v)) r := by
    rw [← run_add,show d+remain v=remain s from u.symm,show mass v=mass s from m]
    exact p
  by_cases z : v.pc=.grow
  · have b : mass v%2=1 := m.symm ▸ (e z).1
    have y : v.y=0 := (e z).2
    have h' : early v=late (Stop.report (layout (mass v)) 0 (start (mass v) j)) := by
      rw [start_report]
      simp [early,entry,late,cycling,mass,z,y]
    rw [show remain v=0 by simp [remain,z],run] at w'
    change Rel (early v) (run x d)
    rw [h']
    exact .cycle b w' ((q (e z).1).after _)
  exact .first z f ⟨j,r,w'⟩ (fun b => (q (m ▸ b)).after _)

def simulation : Realizes program (detector false) where
  Rel := Rel
  finish := by
    intro c x h g
    exact ⟨0,(halt_signal h).mpr g⟩
  advance := by
    intro c x h g
    cases h with
    | first a h w q => exact ⟨_,handoff a h w q g⟩
    | cycle b h q =>
      rw [h.again b]
      exact ⟨_,h.next.1,.cycle b h.next.2 (q.after _),fun i _ => q i⟩

theorem valid (i j : Nat) : simulation.Rel ⟨.drain,i,j⟩ (install i j) := by
  let s : Config Transfer.PC := ⟨.drain,i,j⟩
  have h : Front s (install i j) := .carry (t:=0) (incoming i j) (Transfer.initial i j)
    (.drain i j 0 (Nat.zero_le _))
  refine Rel.first (by intro h;contradiction : s.pc≠.grow) h ?_ ?_
  · have a : remain s=delay i j := by simp only [s,remain,delay,Transfer.last];omega
    rw [Loaded,a]
    exact ⟨_,_,waiting i j⟩
  intro b t
  rw [fires]
  change (i+j)%2=1 at b
  omega

theorem correct (i j : Nat) :
    Halts (step program) (stopped program) ⟨.drain,i,j⟩ ↔
    (detector false).eventually (encoder.row (Transfer.input i j)) :=
  simulation.correct (valid i j)

theorem even (i j : Nat) :
    Halts (step program) (stopped program) ⟨.drain,i,j⟩ ↔ (i+j)%2=0 := by
  rw [show Halts _ _ _ ↔ (detector false).eventually (install i j) from correct i j]
  simp [Detector.eventually,fires]

end Rule30.Two.LiveCycle
