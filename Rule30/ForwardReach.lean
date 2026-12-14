import Rule30.ForwardReachBank

/-!
One ordinary Rule 30 orbit. A physical command crosses a blank gap
and toggles exactly one of two arbitrary bits. The changed site, read
again on any later epoch, chooses which of two more bits to toggle.
The growing construction adds a disjoint link at each positive epoch.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall

/-- A load and a write on epoch n. At epoch m the first write is
present again, and its selected bit controls the second pair. -/
def Passage (x : Row) (r n m : Nat) (l : Link) (q : Bool) :=
  let a := rays x (epoch r n+l.load)
  let b := rays x (epoch r n+l.write)
  let c := rays x (epoch r m+l.write)
  let d := rays x (epoch r m+l.use)
  l.command (rays x (epoch r n))=q ∧
  l.input b=(l.input a).toggle q ∧
  b (l.site q)=(!a (l.site q)) ∧
  b (l.site (!q))=a (l.site (!q)) ∧
  cells c l.d=cells b l.d ∧
  l.output d=(l.output c).toggle (c (l.site q))

/-- A completed eight-tick controller write at the transmitting site. -/
def Commit (x : Row) (r n : Nat) (l : Link) (y q : Bool) :=
  let t := epoch r (n+1)
  let before := strip (rays x (t-8)) 1
  let after := strip (rays x t) 1
  before.state.address=true ∧ before.p.y=y ∧ before.p.z=(!q) ∧
  (strip (rays x (t-8+2)) 1).h.a=false ∧
  after.p.y=y ∧ after.p.z=q ∧ l.tap=8 ∧ l.command (rays x t)=q

variable {x : Tape} {r n m i : Nat} {l : Link} {y q : Bool}

theorem Live.physical (a : Live x r n l) (e : n≤m) (u : l.command (base x r n)=q) :
    Passage (row x) r n m l q := by
  have w := a.select
  rw [u] at w
  have g := (l.input (steps x (epoch r n+l.load))).write q
  rw [←w,Link.index,Link.index,Link.index,Link.index] at g
  have h := (a.later e).armed.use
  rw [(a.command e).trans u,Link.index] at h
  unfold Passage
  simp only [actual]
  rw [show steps x (epoch r m+l.use)=steps (base x r m) l.use from steps_add _ _ _,
    show steps x (epoch r m+l.write)=steps (base x r m) l.write from steps_add _ _ _]
  exact ⟨u,w,g.1,g.2,by rw [base,←steps_add];exact a.held e _,h⟩

theorem Loaded.commit (a : Loaded x r y q) (b : l.tap=8) (n : Nat) :
    Commit (row x) r n l y q := by
  obtain ⟨p,s,v,k⟩ := a.recent n
  obtain ⟨j,f,g,h⟩ := recent_write y q
  unfold Commit
  simp only [actual]
  rw [p,s,v,h,Link.command,b,k]
  exact ⟨j,f,g,rfl,rfl,rfl,rfl,rfl⟩

/-- With just 38 seed cells, Z is written immediately before the launch
and chooses a remote physical destination in every later passage. -/
theorem transmitted (y q : Bool) (n m : Nat) (e : n+1≤m) :
    let x := program y q
    let l := link x 37 0
    Commit (row x) 37 n l y q ∧ Passage (row x) 37 (n+1) m l q := by
  obtain ⟨a,b⟩ := program_link y q 0 (n+1) (by omega)
  exact ⟨(program_loaded y q).commit rfl n,a.physical e b⟩

/-- Arbitrarily many pairs loaded independently in a finite initial
patch. The first command is a freshly written output from another pair. -/
theorem machine (y : Bool) (p : Program) (n t u : Nat) (e : t+1≤u) :
    let x := compiled y p (n+1)
    let r := limit p (n+1)
    Commit (row x) r t (slot p 0) y (p 0).q ∧
    (∀ i, i≤n →
      let l := slot p i
      Passage (row x) r (t+1) u l (p i).q ∧
      l.input (rays (row x) (epoch r (t+1)+l.load))=(p i).a ∧
      l.output (rays (row x) (epoch r (t+1)+l.write))=(p i).b ∧
      l.output (rays (row x) (epoch r u+l.use))=(p i).b.toggle (!((p i).a.get (p i).q))) ∧
    (∀ i, i≤t → Passage (row x) r (t+1) u (link x r i) (p (n+1)).q) := by
  refine ⟨(loaded y p (n+1)).commit rfl t,?_,?_⟩
  · intro i v
    obtain ⟨a,b⟩ := bank y p (show i<n+1 by omega) (t+1)
    have k := (bank y p (show i<n+1 by omega) u).2
    refine ⟨a.physical e b.command,?_⟩
    simp only [actual]
    rw [steps_add,steps_add,steps_add]
    exact ⟨b.first,b.second,k.run.2⟩
  · intro i v
    obtain ⟨a,b⟩ := generated y p (n+1) (show i<t+1 by omega)
    exact a.physical e b

/-- Even on the one-cell orbit there are unboundedly many disjoint
links, spanning unbounded distances, visited on every subsequent epoch. -/
theorem single_cell (i n m : Nat) (a : 0<i) (e : i<n) (u : n≤m) :
    let l := link single 0 i
    l.tap+i+12831≤l.d ∧ l.d+4226≤(link single 0 n).tap ∧
    epoch 0 n+l.use<epoch 0 (n+1) ∧ Passage (row single) 0 n m l true := by
  obtain ⟨h,b⟩ := automatic.retained a e
  exact ⟨(automatic.distance i).2 a,automatic.disjoint e,h.time,h.physical u b⟩

end Rule30.ForwardReach
