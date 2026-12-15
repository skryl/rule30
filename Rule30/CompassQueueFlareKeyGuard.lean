import Rule30.CompassQueueFlareKey

/-! On any orbit starting to the right of the four-cell detector,
a key can appear at most once and excludes every earlier alarm.
No bound on the opening time or distance is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Center.Reverse (word)
open Rim (Boundary)

def begins (x : Row) := ∃ p, Base x 2 p

def address (n : Nat) := gate (n+1)-7
def index (b : Bool) : Index := if b then 1 else 0
def Open (x : Row) (n : Nat) (b : Bool) := Profile x (address n) (index b)
def event (x : Row) := ∃ n b, Open x n b

variable {x : Row} {a : Int} {j : Index} {n t : Nat} {b : Bool}

theorem past (h : Profile (run x t) a j) :
    ∃ c k, Profile x c k ∧ c≤a ∧ (phase k-c)%13=(phase j-a)%13 ∧
      (0<t → 2≤k.val) := by
  induction t generalizing a j with
  | zero => exact ⟨a,j,h,Int.le_refl _,rfl,by omega⟩
  | succ t ih =>
    obtain ⟨k,hk,g,e⟩ := previous h
    have v := closer j
    cases t with
    | zero =>
      exact ⟨a-(↑(distance j):Int),k,g,by omega,by omega,fun _ => hk⟩
    | succ t =>
      obtain ⟨d,i,p,w,z,y⟩ := ih g
      exact ⟨d,i,p,by omega,by omega,fun _ => y (by omega)⟩

theorem bound (z : begins x) (h : Boundary x a) : 2≤a := by
  obtain ⟨p,y⟩ := z
  obtain ⟨q,g,u⟩ := h
  by_cases b : a<2
  · apply False.elim
    apply u
    rw [y _ b,same (i:=p+(a-2)) (j:=p+(a-143-2)) (by omega),
      ←y (a-143) (by omega),g _ (by omega)]
    exact same (by omega)
  omega

theorem clear (z : begins x) (h : Open (run x t) n b) {u : Nat} (l : u≤t) :
    ¬lit (run x u) ∧ (event (run x u) ↔ u=t) := by
  have g : Profile (run (run x u) (t-u)) (address n) (index b) := by
    rw [←run_add,Nat.add_sub_of_le l]
    exact h
  obtain ⟨c,j,p,_,f,e⟩ := past g
  obtain ⟨d,k,r,s,_,_⟩ := past p
  have y := bound z (boundary r)
  have q : phase (index b)=37 := by cases b <;> rfl
  rw [q,address,gate] at f
  refine ⟨p.1.quiet (by omega) (by omega),?_⟩
  constructor
  · rintro ⟨a,v,w⟩
    by_cases g : u=t
    · exact g
    have m := excluded j (e (by omega))
    have a1 := Rim.unique (boundary p) (boundary w)
    have a2 := p.2
    rw [a1,w.2] at a2
    cases v
    · exact False.elim (m.1 a2.symm)
    exact False.elim (m.2 a2.symm)
  rintro rfl
  exact ⟨n,b,h⟩

theorem unique (z : begins x) (h : Open (run x t) n b) {u m : Nat} {d : Bool}
    (g : Open (run x u) m d) : t=u ∧ n=m ∧ b=d := by
  have e : t=u := by
    rcases Nat.le_total t u with l|l
    · exact (clear z g l).2.mp ⟨_,_,h⟩
    exact ((clear z h l).2.mp ⟨_,_,g⟩).symm
  subst u
  have f := Rim.unique (boundary h) (boundary g)
  have l := h.2
  rw [f,g.2] at l
  exact ⟨rfl,by unfold address gate at f;omega,by cases b <;> cases d <;> revert l <;> decide⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
