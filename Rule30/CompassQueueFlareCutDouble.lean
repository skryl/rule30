import Rule30.CompassQueueFlareCutTrial

/-! A fixed spacing change. Put one ordinary period between
successive payload sites so all waves reach the receiver with
the same profile. The source computation uses the original tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
open Bell.Crest.Scan.Relay
open Pulse (Word)
open Flare.Relay (atStep target Active)

private def spread : Word → Word
  | a::b::c::v => true::false::true::a::b::c::spread v
  | v => true::false::true::v

def stretch : Word → Word
  | a::b::c::v => a::b::c::spread v
  | v => v

def middle (v : Word) := (v.flatMap fun b => [true,b])++[true]

private theorem tail (v : Word) (c : Bool) :
    spread (blocks v++[c])=blocks (middle v)++[c] := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    change true::false::true::d::false::true::spread (blocks v++[c])=_
    rw [ih]
    rfl

theorem stretched (b : Bool) (v : Word) (c : Bool) :
    stretch (tape b v c)=tape b (middle v) c := by
  change b::false::true::spread (blocks v++[c])=_
  rw [tail];rfl

theorem form {w : Word} (f : Form w) : Form (stretch w) := by
  obtain ⟨b,v,c,rfl⟩ := f
  exact ⟨_,_,_,stretched b v c⟩

theorem length (v : Word) : (middle v).length=2*v.length+1 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change (true::b::middle v).length=_
    rw [List.length_cons,List.length_cons,ih,List.length_cons];omega

private theorem recover (v u : Word) (h : middle v=middle u) : v=u := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons _ _ => exact False.elim (by have z := congrArg List.length h;rw [length,length] at z;simp at z;omega)
  | cons b v ih =>
    cases u with
    | nil => exact False.elim (by have z := congrArg List.length h;rw [length,length] at z;simp at z;omega)
    | cons d u =>
      change true::b::middle v=true::d::middle u at h
      simp only [List.cons.injEq] at h
      rw [h.2.1,ih _ h.2.2]

private theorem pull (b d : Bool) (v u : Word) (c e : Bool)
    (h : tape b v c=tape d u e) : b=d ∧ v=u ∧ c=e := by
  have g := congrArg List.length h
  rw [lengths,lengths] at g
  have l : v.length=u.length := by omega
  induction v generalizing b d u with
  | nil =>
    cases u with
    | nil => change [b,false,true,c]=[d,false,true,e] at h;simp_all
    | cons _ _ => simp at l
  | cons a v ih =>
    cases u with
    | nil => simp at l
    | cons f u =>
      change b::false::true::tape a v c=d::false::true::tape f u e at h
      simp only [List.cons.injEq] at h
      have z := ih a f u h.2.2.2 (by simp_all) (by simp_all)
      exact ⟨h.1,by rw [z.1,z.2.1],z.2.2⟩

theorem injective {w u : Word} (a : Form w) (b : Form u)
    (e : stretch w=stretch u) : w=u := by
  obtain ⟨p,v,c,rfl⟩ := a
  obtain ⟨q,z,d,rfl⟩ := b
  rw [stretched,stretched] at e
  obtain ⟨rfl,h,rfl⟩ := pull _ _ _ _ _ _ e
  rw [recover v z h]

private theorem symbols (v : Word) (c : Bool) (j : Nat) :
    (middle v++[c])[j]?=some false ↔ j%2=1 ∧ (v++[c])[j/2]?=some false := by
  induction v generalizing j with
  | nil =>
    change [true,c][j]?=some false ↔ _
    match j with
    | 0 => simp
    | 1 => simp
    | j+2 =>
      rw [List.getElem?_eq_none (by simp <;> omega),List.getElem?_eq_none (by simp <;> omega)]
      simp
  | cons d v ih =>
    change (true::d::(middle v++[c]))[j]?=some false ↔ _
    match j with
    | 0 => simp
    | 1 => simp
    | j+2 =>
      rw [show (j+2)/2=j/2+1 by omega,show (j+2)%2=j%2 by omega]
      exact ih j

theorem fault (b : Bool) (v : Word) (c : Bool) (j : Nat) :
    Fault b (middle v++[c]) j ↔ j%2=0 ∧ Fault b (v++[c]) (j/2) := by
  cases j with
  | zero => simp [Fault]
  | succ j =>
    rw [Fault,symbols]
    by_cases p : j%2=1
    · rw [show (j+1)/2=j/2+1 by omega,Fault]
      simp [p,show (j+1)%2=0 by omega]
    simp [p,show (j+1)%2≠0 by omega]

theorem doubled {b : Bool} {v : Word} {c : Bool} {i : Nat}
    (q : FaultAt b (v++[c]) i) : FaultAt b (middle v++[c]) (2*i) := by
  constructor
  · rw [fault,show 2*i/2=i by omega]
    exact ⟨by omega,q.1⟩
  intro j l h
  exact q.2 (j/2) (by omega) ((fault _ _ _ _).mp h).2

theorem paired {w : Word} (f : Form w) :
    (∀ j,Active (atStep w j) ∧ Active (atStep (stretch w) j)) ∨
    ∃ k, FirstMark w (3*k+1) ∧ FirstMark (stretch w) (3*(2*k)+1) := by
  obtain ⟨b,v,c,rfl⟩ := f
  rw [stretched]
  rcases alternatives b (v++[c]) with ⟨rfl,q⟩|⟨i,q⟩
  · left
    have h : Clear (middle v++[c]) := by
      intro j e
      exact q _ ((symbols v c j).mp e).2
    exact fun j => ⟨endless v c q j,endless _ _ h j⟩
  right
  refine ⟨_,generated _ _ _ q,?_⟩
  have g := generated _ _ _ (doubled q)
  rw [length,show 2*v.length+1+1+2*i=2*(v.length+1+i) by omega] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
