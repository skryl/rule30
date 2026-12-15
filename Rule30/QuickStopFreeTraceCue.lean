import Rule30.QuickStopFreeTracePanel

/-! Phase-free instantaneous alarms on fixed sites. Both triples
use the same three consecutive cells. The sparse pair and the
four zeros agree on every tick. -/
namespace Rule30.Quick.Stop.Free.Trace

inductive Cue where
  | high | low | zeros | pair
deriving DecidableEq

def Cue.lag : Cue → Nat
  | .high => 2
  | .low => 4
  | .zeros | .pair => 3

def Cue.test (q : Cue) (v w : Bool) (z : Trio) := match q with
  | .high => w && z.1 && z.2.1
  | .low => w && !z.1 && !z.2.1
  | .zeros => !w && !z.1 && !z.2.1 && !z.2.2
  | .pair => !v && !z.2.2

def Cue.read (q : Cue) (x : Row) := q.test (x (-33)) (x (-1)) (trio x)

def view (q : Cue) (t : Nat) (z : Trio) :=
  q.test ((0x6fb:Nat).testBit (t%11)) ((0x1a:Nat).testBit (t%11)) z

variable {x : Row} {t k : Nat}

theorem seen (q : Cue) (a : Armed x) (t : Nat) :
    q.read (run x t)=view q t (trio (run x t)) := by
  have y : (column 33).1=0x6fb := by decide +kernel
  have g : run x t (-33)=(field t 33).1 := west a t 32
  have h : run x t (-1)=(field t 1).1 := west a t 0
  rw [Cue.read,g,h,field,y]
  rfl

private theorem quiet (q : Cue) (t : Nat) :
    view q t (waiting t)=false ∧ view q t (settled t)=false := by
  have g : ∀ i : Fin 11,
      view q i.val (waiting i.val)=false ∧ view q i.val (settled i.val)=false := by
    cases q <;> decide +kernel
  simpa only [view,waiting,settled,beat,Nat.mod_mod] using g ⟨t%11,by omega⟩

private theorem active (q : Cue) (l : t<16) :
    view q t (transition t)=true ↔ t=10+q.lag := by
  have g : ∀ i : Fin 16,view q i.val (transition i.val)=true ↔ i.val=10+q.lag := by
    cases q <;> decide +kernel
  exact g ⟨t,l⟩

theorem timing (q : Cue) (a : Armed x) (e : First (trial x) k) :
    q.read (run x t)=true ↔ t=11*k+10+q.lag := by
  have w : q.lag≤4 := by cases q <;> decide
  rw [seen q a,trace a e]
  split
  · rw [(quiet q t).1];simp;omega
  split
  · rw [show view q t=view q (t-11*k) by
      funext z;unfold view;rw [show (t-11*k)%11=t%11 by omega],
      active q (by omega)]
    omega
  rw [(quiet q t).2];simp;omega

theorem exact (q : Cue) (a : Armed x) :
    q.read (run x t)=true ↔ q.lag≤t ∧ reports x (t-q.lag) := by
  by_cases g : ∃ j,trial x j=true
  · obtain ⟨k,e⟩ := earliest g
    rw [timing q a e,a.word e]
    omega
  have e (j : Nat) (_ : j<t+1) : trial x j=false :=
    Bool.eq_false_iff.mpr (fun h => g ⟨j,h⟩)
  rw [seen q a,initial a e (by omega),(quiet q t).1,a.exact_word]
  refine iff_of_false (by decide) ?_
  rintro ⟨_,j,u,_⟩
  exact g ⟨j,u.1⟩

theorem launch (q : Cue) (a : Port.Primed x) :
    q.read (run x t)=true ↔ ∃ j,First (Port.issued x) j ∧ t=Port.arrival x j+q.lag := by
  rw [exact q a.armed,a.exact.2.2.2]
  constructor
  · rintro ⟨l,j,e,y⟩
    exact ⟨j,e,by omega⟩
  rintro ⟨j,e,rfl⟩
  exact ⟨by omega,j,e,by omega⟩

end Rule30.Quick.Stop.Free.Trace
