import Rule30.CompassQueueFlareRunwayZeroRate

/-! One encoding per program. Strip the leading pairs up to the
last one or two letters. The proved domain requires that every
stripped letter was zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
open Pulse (Word)
open Programs (layout nextTask)

def count (w : Word) := (w.length-1)/2
def suffix (w : Word) := w.drop (2*count w)
def allowed (w : Word) := w=prepend (2*count w) (suffix w)
def wait (w : Word) := ticks (2*count w)

def code (b : Bool) : Encoding where
  left := Anchor.code.left
  right := Anchor.code.right
  start w := offset (wait w)
  data w := (codeAt b (wait w)).data (suffix w)

theorem shape (w : Word) : (suffix w).length≤2 := by
  rw [suffix,List.length_drop,count]
  omega

theorem family (s : Tape) (m : Nat) (h : s≠.empty ∨ m=0) :
    count (input s m)=m ∧ suffix (input s m)=tape s ∧ allowed (input s m) := by
  have g : count (input s m)=m := by
    simp only [count,input,prepend,List.length_append,List.length_replicate]
    cases s <;> simp [tape] at * <;> omega
  have k : suffix (input s m)=tape s := by
    rw [suffix,g,input,prepend]
    simp
  exact ⟨g,k,by rw [allowed,g,k];rfl⟩

variable (b : Bool) (w : Word)

theorem installed : (code b).row w=start b (take (suffix w)) (count w) :=
  encoded b (wait w) (suffix w)

theorem initialized (g : allowed w) :
    simulation.Rel (Programs.initial b w) ((code b).row w) := by
  rw [installed]
  have p := init b (take (suffix w)) (count w)
  rwa [input,short (shape w),←show w=prepend (2*count w) (suffix w) from g] at p

theorem works (g : allowed w) :
    Halts nextTask Programs.marked (Programs.initial b w) ↔ alarm.eventually ((code b).row w) :=
  simulation.correct (initialized b w g)

theorem renewal :
    let x := (code b).row w
    (∀ u<wait w,run x u 78=false) ∧ run x (wait w) 78=true ∧
    run x (wait w)=layout b (take (suffix w)) ∧
    run x (wait w) 42=b ∧ Programs.decode (run x (wait w))=take (suffix w) := by
  dsimp only
  rw [installed,start,wait,restored]
  refine ⟨?_,(edge b _).1,rfl,Programs.header b _⟩
  intro u l
  exact (atTime b _ _ u).2 _ (by omega)

def reportDate (b : Bool) (s : Tape) := if b then Live.date s else date s

theorem exact (s : Tape) (m u : Nat) :
    alarm.fires (run (start b s m) u) ↔
      reportDate b s<28644 ∧ u=ticks (2*m)+reportDate b s := by
  by_cases l : u<ticks (2*m)
  · exact iff_of_false (before b s _ u l) (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [start,run_add,restored]
  cases b
  · rw [layout,Runway.exact,show reportDate false s=date s from rfl]
    omega
  rw [layout,Live.exact,show reportDate true s=Live.date s from rfl]
  omega

theorem dates (u : Nat) :
    let r := reportDate b (take (suffix w))
    alarm.fires (run ((code b).row w) u) ↔ r<28644 ∧ u=wait w+r := by
  rw [installed]
  exact exact b _ _ _

theorem edited (s : Tape) (m d t : Nat) (j : Int) :
    Duet.edit (start b s m) (ticks (2*m)+d) j (ticks (2*m)+t)=
    Duet.edit (layout b s) d j t := by
  rw [Duet.edit,Duet.edit,start,run_add,run_add,restored]
  simp only [Nat.add_lt_add_iff_left,
      Nat.add_sub_add_left]

theorem denial {b : Bool} {s : Tape} {d : Nat} {j : Int} (m : Nat)
    (h : ∀ t,¬alarm.fires (Duet.edit (layout b s) d j t)) (u : Nat) :
    ¬alarm.fires (Duet.edit (start b s m) (ticks (2*m)+d) j u) := by
  by_cases l : u<ticks (2*m)
  · rw [Duet.edit,if_pos (by omega)]
    exact before b s _ u l
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [edited]
  exact h t

theorem descent (m : Nat) :
    let t := ticks (2*m)
    let x := start false branch m
    alarm.fires (run x (t+27326)) ∧
    (∀ u,¬alarm.fires (Duet.edit x (t+7090) 7140 u)) ∧
    ¬alarm.eventually (start true branch m) := by
  refine ⟨(exact _ _ _ _).mpr ⟨by decide,rfl⟩,denial (b:=false) (s:=branch) m
    descentVeto.2.2.2.2,?_⟩
  rintro ⟨u,g⟩
  exact (Nat.lt_irrefl 28644) ((exact _ _ _ _).mp g).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
