import Rule30.ForwardLoomBeam

/-! All stations see a quiet approach. The last has no upper
time cutoff. Even its alarms crossing the arrival are controlled. -/
namespace Rule30.ForwardLoom.Beam
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Fir (view view_run)

def station (x : Row) (w r : Nat) := view x (-↑(dist w r))
def dates (f : Feed) (i : Phase) (n d t : Nat) :=
  ∃s,t=d+s ∧ Selvedge.dates f i n s

variable {x y : Row} {w p r n t d : Nat} {f : Feed} {i : Phase}

theorem viewAt (x : Row) (w r t : Nat) (j : Int) :
    run (station x w r) t j=run x t (loc w r j) := by
  rw [station,view_run,view,loc,show -↑(dist w r)+j=j-↑(dist w r) by omega]

theorem front (g : Bounded y) (w : Nat) (l : r≤p) :
    cap (station (source y w p) w r) (10-↑(Time w p r)) := by
  intro j u
  rw [station,view]
  have := total w l
  exact (arrives g w p).2 _ (by omega)

theorem region (g : Bounded y) (l : r≤p) (s : Nat) (j : Int) (b : ↑s-↑w≤j) :
    run (station (source y w p) w r) (Time w p r+s) j=run y s j := by
  rw [viewAt]
  exact transfer g l b

theorem early (h : cap x (10-↑d))
    (v : ∀u : Fin 10,run x (d+(700+u.val)) sensor=false) (l : t<d) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  have no : ¬found x t := by
    intro a
    by_cases b : t+900<d
    · obtain ⟨u,e⟩ := high 0
      rw [←a _ (by omega),h.later _ _ (by unfold sensor;omega)] at e
      contradiction
    let s := d+700-t
    obtain ⟨u,e⟩ := high s
    rw [←a _ (by unfold s;omega),
      show t+(s+u.val)=d+(700+u.val) by unfold s;omega,v] at e
    contradiction
  exact ⟨no,fun a => no (confirmed a)⟩

theorem quiet (g : Bounded y) (h : Selvedge.Ready y f i n)
    (l : r≤p) (b : 1600≤w) (a : t<Time w p r) :
    ¬found (station (source y w p) w r) t ∧
    ¬detector.fires (run (station (source y w p) w r) t) := by
  apply early (front g w l) _ a
  intro u
  rw [region g l _ _ (by unfold sensor;omega)]
  simpa using h.blank 0 (Nat.zero_le _) u

theorem starts (g : Bounded y) (h : Selvedge.Ready y f i n) (w p t : Nat) :
    (found (source y w p) t ↔ dates f i n (dist w p) t) ∧
    (detector.fires (run (source y w p) t) ↔ dates f i n (dist w p) t) := by
  obtain ⟨a,b⟩ := arrives g w p
  by_cases e : t<dist w p
  · have z (u : Fin 10) : run (source y w p) (dist w p+(700+u.val)) sensor=false := by
      rw [run_add,a]
      simpa using h.blank 0 (Nat.zero_le _) u
    have v : ¬dates f i n (dist w p) t := by rintro ⟨s,q,_⟩;omega
    have u := early b z e
    exact ⟨iff_of_false u.1 v,iff_of_false u.2 v⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have eq : found (source y w p) (dist w p+s) ↔ found y s := by
    unfold found
    simp only [Nat.add_assoc,run_add (source y w p) (dist w p),a]
  rw [eq,run_add,a,(h.alarm _).1,(h.alarm _).2,dates]
  simp

theorem covered (g : Bounded y) (h : Selvedge.Ready y f i n)
    (l : r≤p) (s : Nat) (b : s+4964≤w) :
    let u := station (source y w p) w r
    (found u (Time w p r+s) ↔ Selvedge.dates f i n s) ∧
    (detector.fires (run u (Time w p r+s)) ↔ Selvedge.dates f i n s) := by
  intro u
  have m : found u (Time w p r+s) ↔ found y s := by
    unfold found
    have e (k : Nat) (a : k<4096) :
        run u (Time w p r+s+k) sensor=run y (s+k) sensor := by
      rw [Nat.add_assoc]
      exact region g l _ _ (by unfold sensor;omega)
    exact ⟨fun h k a => (e k a).symm.trans (h k a),fun h k a => (e k a).trans (h k a)⟩
  rw [m,(h.alarm _).1,←(h.alarm _).2]
  refine ⟨Iff.rfl,?_⟩
  rw [fires,fires]
  have e (j : Int) (a : -4180≤j) :
      run u (Time w p r+s) (-784+j)=run y s (-784+j) := region g l _ _ (by omega)
  exact ⟨fun h j a c => (e j a).symm.trans (h j a c),fun h j a c => (e j a).trans (h j a c)⟩

theorem tails (g : Bounded y) (h : Selvedge.Ready y f i n) (w p : Nat) :
    (∀j : Int,j< -Selvedge.margin n-25*↑(dist w p) →
      source y w p j=Selvedge.background j) ∧ cap (source y w p) (10-↑(dist w p)) :=
  ⟨west g _ h.west _ _,(arrives g _ _).2⟩

end Rule30.ForwardLoom.Beam
