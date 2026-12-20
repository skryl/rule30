import Rule30.TrackSpoolTurns

/-! One-site causal comparison from X to the entire following Y
script. The edited site is the final candidate X1 high. Regardless
of earlier data, overwriting just that active contact supplies all
of the next Y marks of the prescribed branch. -/
namespace Rule30.TrackSpool.Depth
open Front
set_option Elab.async false
set_option maxHeartbeats 800000

def between (x : Row) (n m : Nat) := run x (stamp m-stamp n)
def poised (x : Row) (z : Int) (n : Nat) (v : Bool) :=
  East x (Front.base z n) ∧ Port x (edge z n) v

variable {x : Row} {z : Int} {a b : Bool} {i n m : Nat}

theorem forward (g : poised x z n b) :
    East (run x (hold n)) (Front.base z (n+1)) ∧ At (run x (hold n)) (edge z (n+1)) b := by
  have e := eastStep g.1 (hold n) (by unfold hold;omega)
  rw [show Front.base z n+↑(hold n)=Front.base z (n+1) by unfold Front.base;rw [Front.tick];omega] at e
  refine ⟨e,?_⟩
  let d := 2^(depth n+1)
  have h : 0<5*d := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have v := repeatGate g.2 (5*d) h
  rw [show 6*(5*d)=hold n by unfold d hold;omega,
    show edge z n-2*↑(5*d:Nat)=edge z (n+1) by
      unfold edge;rw [age,show 2^(40*age n+3)=d from rfl];omega] at v
  exact v

theorem later (g : poised x z n b) (l : n≤m) :
    poised (between x n m) z m b ∧ ∀ i,n<i → i≤m →
      between x n m (site z m i)=b ∧ between x n m (site z m i+3)=(!b) := by
  induction m with
  | zero =>
    have h : n=0 := by omega
    subst n
    rw [between,Nat.sub_self,run]
    exact ⟨g,by intro _ _ _;omega⟩
  | succ m ih =>
    by_cases q : n=m+1
    · subst n
      rw [between,Nat.sub_self,run]
      exact ⟨g,by intro _ _ _;omega⟩
    have k : n≤m := by omega
    have t : stamp n≤stamp m := by
      rcases Nat.eq_or_lt_of_le k with e|e
      · rw [e];exact Nat.le_refl _
      exact Nat.le_of_lt (strictly e)
    have p := ih k
    have h := forward p.1
    have r : between x n (m+1)=run (between x n m) (hold m) := by
      rw [between,between,Front.tick,show stamp m+hold m-stamp n=stamp m-stamp n+hold m by omega,run_add]
    rw [r]
    refine ⟨⟨h.1,h.2.toContact⟩,?_⟩
    intro i a b
    by_cases u : i=m+1
    · subst i;exact contact h.2
    have v : i≤m := by omega
    have c := kept p.1.1 v 0 (by decide)
    simp only [Int.add_zero] at c
    rw [c,kept p.1.1 v 3 (by decide)]
    exact p.2 i a v

theorem installed (z : Int) (n : Nat) (b : Bool) :
    poised (Front.row z b n) z n b := ⟨Front.east _ _ _,(front _ _ _).toContact⟩

theorem set (g : poised x z n b) (a : Bool) : poised (pulse z n x a) z n a := by
  refine ⟨writeEast g.1 a,?_⟩
  rw [pulse,latest]
  exact switched g.2 _

def send (x : Row) (z : Int) (n : Nat) (a : Bool) :=
  between (pulse z (boundary n false) x a) (boundary n false) (boundary n true)

theorem inputSite (h : 0<n) (z : Int) :
    bright z n false (n-1) 1=site z (boundary n false) (boundary n false) := by
  rw [bright,newestX h]

theorem deliver (g : poised x z (boundary n false) b) (h : 0<n) (l : m≤2*n) (a : Bool) :
    poised (send x z n a) z (boundary n true) a ∧ Shows (send x z n a) z n m true a := by
  have s := later (set g a) (Nat.le_of_lt (timing h).1)
  change poised (send x z n a) z (boundary n true) a ∧ _ at s
  refine ⟨s.1,?_,?_,?_,?_⟩
  · rw [phaseAt,s.1.1 _ (by omega),Pulse.base,decide_eq_true (by omega)]
  · intro i _ k _
    rw [zero,s.1.1 _ (by omega),Pulse.base,decide_eq_false]
    omega
  · intro i e r p
    exact (s.2 _ (fresh e p) (brightFits e p)).1
  intro i e
  have q : i<2*n := by omega
  exact (s.2 _ (coldFresh q) (darkFits q)).2

theorem message (g : poised x z (boundary n false) b) (h : 0<n) (l : m≤2*n) (a : Bool) :
    projected (send x z n a) z n m true=
      (⟨DoubleRelay.Bobbin.Weave.slot true,
        Lanes.text true true (if a then letters n else Choice.zeros m)⟩ : Window.Config) :=
  projection (deliver g h l a).2

theorem natural (z : Int) (b : Bool) (n : Nat) (h : 0<n) :
    send (Front.row z b (boundary n false)) z n b=Front.row z b (boundary n true) := by
  have e : pulse z (boundary n false) (Front.row z b (boundary n false)) b=
      Front.row z b (boundary n false) := by
    funext i
    rw [pulse,Window.setAt]
    split
    · rename_i q;rw [q,(copies z b (Nat.le_refl _)).1]
    rfl
  rw [send,e,between,Front.row,Front.row,←run_add,
    Nat.add_sub_of_le (Nat.le_of_lt (strictly (timing h).1))]

end Rule30.TrackSpool.Depth
