import Rule30.QueueDialCodaBlock
import Rule30.RingChoiceBox

/-! A finite bound for each phase, current state with sticky alarm,
and table of all possible open-interval updates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

open RingChoice.Box (Bound)

def count (n : Nat) : Bound (Fin n) :=
  ⟨n,Fin.val,fun x => x.isLt,fun _ _ e => Fin.ext e⟩

def cells (n : Nat) : Bound (Cell n) := (count n).pair Bound.two

def tables (n : Nat) : Bound (Block n) :=
  let b := (cells n).vector n
  (b.pair b).via (fun B => (fun s => B (s,false),fun s => B (s,true))) (by
    intro f g h
    funext x
    rcases x with ⟨s,b⟩
    cases b
    · exact congrFun (congrArg Prod.fst h) s
    exact congrFun (congrArg Prod.snd h) s)

def stages (c n : Nat) : Bound (Stage c n) :=
  (count c).pair ((cells n).pair (tables n))

theorem vectorSize {α : Type} (B : Bound α) (n : Nat) :
    (B.vector n).size=B.size^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B.size*(B.vector n).size=B.size^(n+1)
    rw [ih,Nat.pow_succ']

theorem size (c n : Nat) :
    (stages c n).size=c*(n*2*((n*2)^n*(n*2)^n)) := by
  change c*(n*2*(((cells n).vector n).size*((cells n).vector n).size))=_
  rw [vectorSize];rfl

theorem recur {β : Type} (B : Bound β) (f : Nat → β) (g : β → β)
    (step : ∀i,f (i+1)=g (f i)) (m : Nat) :
    ∃k,k≤B.size ∧ f m=f k := by
  obtain ⟨i,j,l,u,h⟩ := B.collide f
  have period (k : Nat) : f (j+k)=f (i+k) := by
    induction k with
    | zero => exact h.symm
    | succ k ih => rw [←Nat.add_assoc,←Nat.add_assoc,step,step (i+k),ih]
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases low : m≤B.size
    · exact ⟨m,low,rfl⟩
    obtain ⟨k,y,z⟩ := ih (i+(m-j)) (by omega)
    exact ⟨k,y,by rw [show m=j+(m-j) by omega,period];exact z⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
