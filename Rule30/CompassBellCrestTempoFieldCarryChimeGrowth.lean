import Rule30.CompassBellCrestTempoFieldCarryChimeRead

/-! The productive suffix tests a newly generated one every three
physical visits. Every such test is positive or all are silent,
according to the selector actually returned by the preceding data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

def root (w : Word) := current w w.length
def visit (w : Word) (n : Nat) := w.length+3*n

theorem letters (w : Word) (n : Nat) :
    menu w (visit w n)=true ∧ menu w (visit w n+1)=false ∧
    menu w (visit w n+2)=false := by
  simp only [visit,tailMenu w _ (by omega : w.length≤w.length+3*n),
    tailMenu w _ (by omega : w.length≤w.length+3*n+1),
    tailMenu w _ (by omega : w.length≤w.length+3*n+2),tick]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem sizeTail (w : Word) (k : Nat) (h : w.length≤k) : lengthAt w k=gap (k-w.length) := by
  rw [lengthAt,List.drop_eq_nil_of_le h]
  rfl

theorem returns (w : Word) (n : Nat) :
    current w (visit w n)=root w ∧ date w (visit w n)=date w w.length+64*n := by
  induction n with
  | zero => simp [visit,root]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := letters w n
    have e := ih.1
    unfold current at e ⊢
    have z : w.length≤visit w n := by unfold visit;omega
    have v : (visit w n-w.length)%3=0 := by unfold visit;omega
    rw [show visit w (n+1)=visit w n+1+1+1 by unfold visit;omega,
      Recur.state,Recur.state,Recur.state,e,a,b,c,date,date,date,ih.2,
      sizeTail w _ z,sizeTail w _ (by omega),sizeTail w _ (by omega)]
    constructor
    · cases root w <;> rfl
    simp [gap,v,show (visit w n+1-w.length)%3=1 by omega,
      show (visit w n+1+1-w.length)%3=2 by omega]
    omega

theorem selectors (w : Word) (n : Nat) :
    current w (visit w n+1)=root w ∧ current w (visit w n+2)=(!root w) := by
  have p := (returns w n).1
  obtain ⟨a,b,_⟩ := letters w n
  unfold current at p ⊢
  rw [Recur.state,p,a,Recur.state,Recur.state,p,a,b]
  cases root w <;> exact ⟨rfl,rfl⟩

theorem loopState (w : Word) (n : Nat) :
    go (start w) (date w w.length+64*n)=test (root w) n := by
  rw [←(returns w n).2,after,(returns w n).1,
    List.drop_eq_nil_of_le (by unfold visit;omega),scene,if_pos rfl,branch,
    if_pos (by unfold visit;omega),show (visit w n-w.length)/3=n by unfold visit;omega]

theorem unbounded (w : Word) (n : Nat) :
    (go (start w) (date w w.length+64*n)).tape.length=64*(n+1) := by
  rw [loopState]
  exact repsLength _ _

theorem recurring (w : Word) (n : Nat) :
    target.marked (go (start w) (date w w.length+64*n+1)) ↔ root w=true := by
  rw [←(returns w n).2,atOne,(returns w n).1,(letters w n).1,Bool.and_true]

theorem rawTests (w : Word) (k : Nat) (h : w.length≤k) :
    mark (seed w) k=true ↔ root w=true ∧ ∃n,k=visit w n := by
  rw [sample,atOne,Bool.and_eq_true]
  constructor
  · rintro ⟨p,q⟩
    have r := lane w k q
    let n := (k-w.length)/3
    have d : k=visit w n := by unfold visit n;omega
    rw [d,(returns w n).1] at p
    exact ⟨p,n,d⟩
  rintro ⟨p,n,rfl⟩
  exact ⟨(returns w n).1.trans p,(letters w n).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
