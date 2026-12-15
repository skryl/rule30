import Rule30.HiddenTileFirCode

/-! Either moving head can control every subsequent choice. The
comparison orbits edit one cell at the actual command. The early
quiet interval and the first positive date use the stationary alarm. -/
namespace Rule30.HiddenTile.Fir
open Difference.Pivot
open Difference.Pivot.Port (Card applyAll duration origin contact)
open Mast (reading writing site)

def History (v : Nat → Row) (b : Bool) (n : Nat) :=
  (∀t,t<n → ¬detector.fires (v t)) ∧
    if b then detector.fires (v n) else ∀ t,n≤t → ¬detector.fires (v t)

def Veto (x : Row) (l r : Bool) (cs : List Card) (d j : Nat) :=
  let v := Alder.change x d (offset cs.length+↑j)
  Port.State (v 4852) l r (width cs.length) false cs ∧
    History v (answer l r (applyAll false cs))
      (date cs.length+due l r (applyAll false cs) false)

variable {x : Row} {a b l r : Bool} {cs : List Card} {h : Int} {d j : Nat}

theorem view_history (x : Row) (h : Int) (d j t : Nat) :
    Reed.history (view x h) d j t=view (Alder.change x d (h+↑j) t) h := by
  rw [Alder.change,Reed.history]
  split
  · exact view_run _ _ _
  rw [Mast.altered,view_run]
  have e : Mast.flip (view (run x d) h) ↑j=view (Mast.flip (run x d) (h+↑j)) h := by
    funext i
    simp [view,Mast.flip]
  rw [e,view_run]

theorem History.existsHit {v : Nat → Row} (g : History v b d) :
    (∃ t,detector.fires (v t)) ↔ b=true := by
  constructor
  · rintro ⟨t,e⟩
    by_cases f : b=true
    · exact f
    exfalso
    have u := g.2
    rw [if_neg f] at u
    exact u t (Nat.le_of_not_lt (fun l => g.1 _ l e)) e
  intro f
  have u := g.2
  rw [if_pos f] at u
  exact ⟨_,u⟩

theorem Set.veto (g : Set x a true l r cs) (u : d≤4852)
    (w : Output (Reed.history (view x (offset cs.length)) d j 4852) false
      (view (Port.chain l r (width cs.length) cs) (offset cs.length))) :
    Veto x l r cs d j := by
  rw [view_history] at w
  have s := w.state
  refine ⟨s,?_⟩
  have q := s.finish
  rw [Alder.change,if_neg (by omega),←run_add,←Nat.add_assoc] at q
  have z := q.alarm (by have := margin cs.length;omega)
  have lo : 4852≤date cs.length := by unfold date contact;omega
  have eq : contact (width cs.length) (4852-d+duration cs.length)=date cs.length-d := by
    unfold date contact;omega
  rw [eq] at z
  constructor
  · intro t ht
    rw [Alder.change]
    split
    · exact g.before (by omega)
    exact z.1 _ (by omega) (by omega)
  have p := z.2
  simp only [Nat.zero_add] at p
  split
  next f =>
    rw [if_pos f] at p
    rw [Alder.change,if_neg (by omega),show ∀ k : Nat,date cs.length+k-d=date cs.length-d+k by intros;omega]
    exact p
  next f =>
    rw [if_neg f] at p
    intro t ht
    rw [Alder.change,if_neg (by omega)]
    exact p _ (by omega)

theorem Set.writer (g : Set x a true l r cs) :
    Veto x l r cs (writing a) (site a) :=
  g.veto (by cases a <;> decide) (Ready.writer g)

theorem Set.child (g : Set x a true l r cs) :
    Veto x l r cs (reading a) 849 :=
  g.veto (by cases a <;> decide) (Ready.child g)

theorem Veto.opposite (g : Set x a true false true cs)
    (q : Veto x false true cs d j) (u : Port.Live cs) :
    (∃ t,detector.fires (Alder.change x d (offset cs.length+↑j) t)) ↔
      ¬detector.eventually x := by
  rw [q.2.existsHit,g.accept,show applyAll false cs=(!applyAll true cs) from Port.dual u true]
  cases applyAll true cs <;> decide

end Rule30.HiddenTile.Fir
