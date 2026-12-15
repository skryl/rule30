import Rule30.TwoSixValveScoutSearch

/-!
Every index is discovered online by a unique search trace.
The closed duration is used only in the proof. The operational
discoveries need the pulse stream and one candidate bit.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)

def start : Line := ⟨0,fun _ => 14,fun _ => false,0⟩

def add (s : Board) (u : Line) (t : Nat) (j : Int) : Line :=
  ⟨u.width+1,
   fun k => if k=u.width then j else u.sites k,
   fun k => if k=u.width then Line.read s u j t else u.phases k,
   u.now+t+1⟩

def Grow (s : Board) (u v : Line) :=
  ∃ t j, Search s u (u.prev-1) 0 t j ∧ v=add s u t j

inductive Found (s : Board) : Nat → Line → Prop where
  | empty : Found s 0 start
  | more {n : Nat} {u v : Line} : Found s n u → Grow s u v → Found s (n+1) v

variable {s : Board} {u v z : Line} {n : Nat}

theorem Grow.unique (h : Grow s u v) (g : Grow s u z) : v=z := by
  obtain ⟨a,j,e,rfl⟩ := h
  obtain ⟨b,k,f,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := e.unique f
  rfl

theorem Sound.more (h : Sound s u) (g : Grow s u v) :
    Sound s v ∧ v.width=u.width+1 ∧ v.now=u.now+2^u.width*gap s u+1 := by
  obtain ⟨n,j,e,rfl⟩ := g
  obtain ⟨x,y⟩ := e.unique h.find
  subst n j
  obtain ⟨a,b,k⟩ := h.ready
  have l := Pipe.stable h.good k (Nat.dvd_mul_right _ (gap s u))
  refine ⟨⟨h.good,?_,a+2^u.width*gap s u,?_,?_⟩,rfl,rfl⟩
  · intro j g
    by_cases d : j=u.width
    · subst j;simp only [add,if_true]
    simp only [add,if_neg d,h.sites j (by simp only [add] at g;omega)]
  · simp only [add];omega
  intro j g
  simp only [add] at g ⊢
  by_cases d : j=u.width
  · subst j
    rw [if_pos rfl,Pipe.capture,Line.read,b,show
      a+u.width+2^u.width*gap s u=a+2^u.width*gap s u+u.width by omega]
    rfl
  rw [if_neg d]
  exact l _ (by omega)

theorem Found.unique (h : Found s n u) (g : Found s n v) : u=v := by
  induction h generalizing v with
  | empty => cases g;rfl
  | more _ h ih =>
    cases g with
    | more x y =>
      rw [←ih x] at y
      exact h.unique y

theorem Found.sound (h : Found s n u) (a : Calibrated s) : Sound s u ∧ u.width=n := by
  induction h with
  | empty => exact ⟨⟨a,fun _ l => False.elim ((Nat.not_lt_zero _) l),
      0,rfl,fun _ l => False.elim ((Nat.not_lt_zero _) l)⟩,rfl⟩
  | more _ h ih =>
    have g := ih.1.more h
    exact ⟨g.1,by rw [g.2.1,ih.2]⟩

theorem exists_line (h : Calibrated s) (n : Nat) : ∃ u, Found s n u := by
  induction n with
  | zero => exact ⟨_,.empty⟩
  | succ n ih =>
    obtain ⟨u,g⟩ := ih
    exact ⟨_,g.more ⟨_,_,(g.sound h).1.find,rfl⟩⟩

theorem Found.taps (h : Found s n u) (a : Calibrated s) (j : Nat) (l : j<n) :
    u.sites j=s.tap j := by
  obtain ⟨g,rfl⟩ := h.sound a
  exact g.sites j l

/-- Start as soon as the request is ready and n taps are known. -/
def Wait (s : Board) (n ready t : Nat) :=
  ∃ u, Found s n u ∧ t=max ready u.now

theorem Wait.unique {r a b : Nat} (h : Wait s n r a) (g : Wait s n r b) : a=b := by
  obtain ⟨u,x,rfl⟩ := h
  obtain ⟨v,y,rfl⟩ := g
  rw [x.unique y]

theorem Wait.later {r a : Nat} (h : Wait s n r a) : r≤a := by
  obtain ⟨_,_,rfl⟩ := h
  exact Nat.le_max_left _ _

theorem available (h : Calibrated s) (n r : Nat) : ∃ a, Wait s n r a := by
  obtain ⟨u,e⟩ := exists_line h n
  exact ⟨_,_,e,rfl⟩

end Rule30.Two.Six.Valve.Scout
