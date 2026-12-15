import Rule30.HiddenTileHollyEcho

/-! One fixed column carries a periodic trace for as long as the
distinguished state 100 is absent. Every visit removes just one high. -/
namespace Rule30.HiddenTile.Holly.Home

def sensor : Int := -850
def mark (k : Nat) := period*k+1291
def note (f : Feed) (k t : Nat) := run (pack (supply f k) 0) t sensor
def rhythm (f : Feed) (t : Nat) := note f (t/period) (t%period)
def Break (x : Row) (f : Feed) (k : Nat) :=
  (∀t,t<mark k → run x t sensor=rhythm f t) ∧ run x (mark k) sensor≠rhythm f (mark k)
def FirstLoss (x : Row) (p v : Nat) :=
  (∀t,t<v → run x (t+period*p) sensor=run x t sensor) ∧
    run x (v+period*p) sensor≠run x v sensor

variable {x : Row} {f : Feed} {i : Value} {k p t : Nat}

theorem Aligned.stage (g : Aligned x f 0 i) (k : Nat) :
    Cycle (orbit x k) (state f 0 i k) (f k) (supply f (k+1)) := by
  have q := g.after k
  rw [Nat.zero_add] at q
  exact q.ready

theorem ideal (f : Feed) (k : Nat) :
    Cycle (pack (supply f k) 0) 0 (f k) (supply f (k+1)) :=
  (initial f k 0).ready

theorem rhythm.atTurn (f : Feed) (k : Nat) (a : t<period) :
    rhythm f (period*k+t)=note f k t := by
  rw [rhythm,Nat.mul_add_div (by decide : 0<period),Nat.div_eq_of_lt a,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt a]

theorem rhythm.cycle (a : Repeats f 0 p) (t : Nat) :
    rhythm f (t+period*p)=rhythm f t := by
  have q : Repeats f (t/period) p := ⟨a.1,fun j _ => a.2 j (by omega)⟩
  rw [rhythm,rhythm,Nat.add_mul_div_left _ _ (by decide : 0<period),Nat.add_mul_mod_self_left,
    note,note,q.same]

theorem rhythm.high (f : Feed) (k : Nat) : rhythm f (mark k)=true := by
  rw [mark,rhythm.atTurn _ _ (by decide),note,sensor,(ideal _ _).pulse]
  rfl

theorem Aligned.gate (g : Aligned x f 0 i) (k : Nat) :
    run x (period*k+1290) (-851)=true ∧ run x (period*k+1290) (-850)=false ∧
    run x (period*k+1290) (-849)=decide (state f 0 i k=4) := by
  rw [run_add]
  exact (g.stage k).gate

theorem Aligned.pulse (g : Aligned x f 0 i) (k : Nat) :
    run x (mark k) sensor=decide (state f 0 i k≠4) := by
  rw [mark,run_add]
  exact (g.stage k).pulse

theorem Aligned.trace (g : Aligned x f 0 i) (t : Nat) :
    run x t sensor≠rhythm f t ↔ t%period=1291 ∧ state f 0 i (t/period)=4 := by
  let n := t/period
  have u : t=period*n+t%period := (Nat.div_add_mod _ _).symm
  by_cases q : t%period=1291
  · have e : t=mark n := by rw [q] at u;exact u
    change _ ↔ _ ∧ state f 0 i n=4
    rw [q]
    conv => lhs;rw [e,g.pulse,rhythm.high]
    simp
  have e := (g.stage n).equal (ideal f n) (t:=t%period)
    (Nat.le_of_lt (Nat.mod_lt t (by decide : 0<period))) q
  have h : run x t sensor=rhythm f t := by
    conv => lhs;rw [u,run_add]
    exact e
  simp [q,h]

theorem Aligned.forever (g : Aligned x f 0 i) (a : Repeats f 0 p)
    (b : ∀k,state f 0 i k≠4) (t : Nat) :
    run x (t+period*p) sensor=run x t sensor := by
  have e (u : Nat) : run x u sensor=rhythm f u :=
    Decidable.byContradiction (fun q => b _ ((g.trace u).mp q).2)
  rw [e,e,rhythm.cycle a]

theorem Aligned.halts (g : Aligned x f 0 i)
    (a : ∀u,u<k → state f 0 i u≠4) (b : state f 0 i k=4) : Break x f k := by
  constructor
  · intro t l
    apply Decidable.byContradiction
    intro e
    obtain ⟨u,v⟩ := (g.trace t).mp e
    exact a _ (by unfold mark period at *;omega) v
  rw [g.pulse,rhythm.high,b]
  decide

theorem Break.loss (g : Break x f k) (a : Repeats f 0 p) (l : p≤k) :
    FirstLoss x p (mark (k-p)) := by
  have h := a.1
  have e : mark (k-p)+period*p=mark k := by unfold mark period;omega
  constructor
  · intro t u
    rw [g.1 _ (by omega),g.1 _ (by unfold period at *;omega),rhythm.cycle a]
  rw [e,g.1 (mark (k-p)) (by unfold period at *;omega),←rhythm.cycle a,e]
  exact g.2

end Rule30.HiddenTile.Holly.Home
