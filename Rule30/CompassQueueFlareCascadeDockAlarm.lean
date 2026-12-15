import Rule30.CompassQueueFlareCascadeDock

/-! The first genuine mark now lies at the physical trigger itself.
The comparison uses one cell at equal spatial coordinates but at
the two respective launch times. The duration calculation uses b. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
open Pulse (Word)
open CTS (initial next)
open Focus.Path (state plus elapsed)
open ForwardLoom.Switch.Cascade (program target)
open Prefix (alarm)

variable (u : Word) (b : Bool)

def count := launch (3*index u) (output (weight u) b)-launch 0 (input u b)
def ticks := 16*count u b
def board := Dock.board target (input u b) (index u) (count u b)
def reader := Dock.clock target (input u b) (index u) (count u b)
def pin := Dock.pin target (depth u) (index u)
def flight := Dock.flight target (depth u) (index u)
def contact := run (board u b) (ticks u b)

theorem rate : Couple.period target=16 := rfl

theorem phase : Queue.phase program (3*index u)=target.mark := by
  apply Fin.ext
  change 3*index u/3%3=2
  unfold index depth
  omega

theorem negative : ¬Halts next target.marked (initial program (input u false)) := by
  obtain ⟨p,g⟩ := consume u false
  rintro ⟨i,z⟩
  by_cases l : i<depth u
  · exact g i l z
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [plus,p] at z
  exact unmarked (weight u) ⟨j,z⟩

theorem timing (h : 2≤weight u) :
    elapsed program (input u b) (index u)=count u b := by
  rw [elapsed,state,(ending u b h).1]
  rfl

theorem source (h : 2≤weight u) :
    Halts next target.marked (initial program (input u b)) ↔ b=true := by
  refine ⟨?_,fun z => ⟨_,(test u b h).mpr z⟩⟩
  cases b
  · exact fun g => False.elim (negative u g)
  exact fun _ => rfl

def answer (h : 2≤weight u) : Couple.Answer target :=
  Dock.answer (p:=target) (path u b h).live (timing u b h) (phase u)
    (fun g => (test u b h).mpr ((source u b h).mp g))

theorem result (h : 2≤weight u) :
    alarm.eventually (board u b) ↔ b=true :=
  (answer u b h).correct.symm.trans (source u b h)

theorem physical (h : 2≤weight u) :
    (reader u b).tap (3*index u+1)+↑(ticks u b)=pin u := by
  have z := Dock.physical (p:=target) (timing u b h)
  rw [size,rate] at z
  exact z

theorem read (h : 2≤weight u) :
    let q := reader u b
    let n := count u b
    let i := index u
    let s := state program (input u b) i
    q.Loaded program ∧ q.State s n ∧ q.parse (q.row n) (3*i) (output (weight u) b)=true ∧
      (q.Mark 3 2 (q.row n) ↔ b=true) ∧
      Cascade.simulation.Rel s (contact u b) := by
  obtain ⟨d,f,g,_⟩ := Dock.read (p:=target) (path u b h).live (timing u b h) (phase u)
  dsimp only at d f g ⊢
  have eq : (state program (input u b) (index u)).tape=output (weight u) b := by
    rw [state,(ending u b h).1]
    rfl
  rw [show target.prog=program from rfl,eq] at f
  refine ⟨Dock.raw ..,d,f,g.trans (test u b h),?_⟩
  have y := Couple.Answer.Rel.launch (answer u b h) (index u) (path u b h)
  change Couple.Answer.Rel target _ (run (board u b)
    (16*elapsed program (input u b) (index u))) at y
  rw [timing u b h] at y
  exact y

theorem sameCell (h : 2≤weight u) :
    Copy.flip (contact u false) (pin u)=contact u true := by
  have z (c : Bool) : (state program (input u c) (index u)).tape.head?=some c := by
    rw [state,(ending u c h).1]
    exact present ..
  have d := Dock.exchange (p:=target) (path u false h).live (timing u false h)
    (path u true h).live (timing u true h) (by rw [size,size])
    (by rw [show target.prog=program from rfl,z];decide) (z true)
  rw [size,rate] at d
  exact d

theorem firstHit (h : 2≤weight u) :
    Flare.first (board u true) (ticks u true+flight u) := by
  have a := Dock.sent (p:=target) (path u true h).live (timing u true h)
    (((test u true h).mpr rfl).2)
  rw [size,rate] at a
  exact a

theorem quiet (h : 2≤weight u) : ∀ t,¬alarm.fires (run (board u false) t) :=
  fun t g => Bool.false_ne_true ((result u false h).mp ⟨t,g⟩)

theorem release (h : 2≤weight u) :
    Flare.first (Copy.flip (contact u false) (pin u)) (flight u) := by
  rw [sameCell u h]
  have a := firstHit u h
  constructor
  · rw [contact,←run_add]
    exact a.1
  intro t l
  rw [contact,←run_add]
  exact a.2 _ (by omega)

theorem veto (h : 2≤weight u) :
    ∀ t,¬alarm.fires (run (Copy.flip (contact u true) (pin u)) t) := by
  have f : Copy.flip (contact u true) (pin u)=contact u false := by
    rw [←sameCell u h]
    funext i
    unfold Copy.flip
    split <;> simp_all
  intro t
  rw [f,contact,←run_add]
  exact quiet u h _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
