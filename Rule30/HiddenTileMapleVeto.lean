import Rule30.HiddenTileMapleCode

/-! The writer and its generated child can each be changed in a
separate diagnostic orbit. The job emits zero. Every later stage
runs normally from that new selector and the original continuation. -/
namespace Rule30.HiddenTile.Maple
open Fir (view view_history Output)
open Pine (Below)
open Difference.Pivot.Port (Card applyAll)
open Rotor.Front.Pair.Compass.Queue.Flare
open Alder (change)

def rel (p d : Nat) := elapsed p+8642+d
def contact (j : Int) (p r : Nat) := atSite j p-8696+↑r
def editedRun (x : Row) (j : Int) (p d r : Nat) := change x (rel p d) (contact j p r)

variable {x y : Row} {s b : Bool} {c : Card} {j : Int} {d r n t : Nat} {as es : List Card}

theorem transferred
    (p : Output (Reed.history (view (run x 8642) (j-8696)) d r 4323)
      false (view y (j-8696))) :
    let z := change x (8642+d) (j-8696+↑r) 12965
    z (j-8695)=false ∧ Below z (j-8695) y := by
  rw [view_history] at p
  dsimp only
  rw [show (12965:Nat)=8642+4323 from rfl,Alder.resume]
  constructor
  · simpa only [view,show j-8696+1=j-8695 by omega] using p.1
  intro i hi
  have z := p.2 (i-(j-8696)) (by omega)
  simpa only [view,show j-8696+(i-(j-8696))=i by omega] using z

def Reset (x : Row) (j : Int) (as es : List Card) (y : Row) (d r : Nat) :=
  State (editedRun x j as.length d r (elapsed as.length+12965))
    (atSite j as.length-8695) false es y

theorem State.reset (_g : State x j s (as++c::es) y)
    (p : Output (Reed.history (stage x j as.length) d r 4323)
      false (view (line (atSite j as.length-8695) es y) (atSite j as.length-8696))) :
    Reset x j as es y d r := by
  rw [Reset,editedRun,rel,contact,Nat.add_assoc,Alder.resume]
  rw [stage,run_add] at p
  exact transferred p

theorem State.writer (g : State x j s (as++c::es) y)
    (p : c.use (applyAll s as)=true) :
    Reset x j as es y 0 738 := by
  have q := g.ready
  rw [p] at q
  exact g.reset q.writer

theorem State.child (g : State x j s (as++c::es) y)
    (p : c.use (applyAll s as)=true) :
    Reset x j as es y 98 831 := by
  have q := g.ready
  rw [p] at q
  exact g.reset q.child

def missed (f : Nat → Row) := ∃ t,11≤t ∧ f (t-11) 2=true ∧ f t 2=false

theorem Trace.event {f : Nat → Row} {m k : Nat} (g : Trace f m (date k) b) :
    missed f ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨u,v,h,l⟩
      rw [g.1 _ (.inr rfl)] at h l
      rw [Column.Heartbeat.prior _ v,h] at l
      exact l.symm
    · simp
  have q : 11≤date k := by unfold date due;omega
  refine ⟨fun _ => rfl,fun _ => ⟨date k,q,?_,(g.2 rfl).2⟩⟩
  rw [g.1 _ (.inl (by omega)),←Column.Heartbeat.prior _ q,(g.2 rfl).1]

theorem conclude {k : Nat} (a : Trace (run x) 0 (date k) s)
    (h : Key.Open (change x d j (elapsed k)) (width k) true)
    (v : change x d j (elapsed k) (Key.tap (width k))=b)
    (l : d≤elapsed k) :
    Trace (change x d j) 0 (date k) b := by
  rw [change,if_neg (by omega)] at h v
  have f : room (width k) (elapsed k-d) := by
    have z := enough k
    unfold room at *
    omega
  have u := Maple.trace h f
  rw [v] at u
  have eq (i : Nat) (g : d≤i) :
      Column.Heartbeat.high (phase (width k) (elapsed k-d)) (i-d)=
      Column.Heartbeat.high 0 i := by
    have y := aligned k
    unfold Column.Heartbeat.high Column.idle
    apply same
    unfold phase at *
    unfold Column.offset site
    omega
  have lo : d<date k := by unfold date due;omega
  constructor
  · intro i li
    rw [change]
    split
    · exact a.1 _ (.inl (by omega))
    have z : i-d<due (width k) (elapsed k-d) ∨ b=false := by
      rcases li with li|li
      · left
        unfold date due at li
        unfold due
        omega
      exact .inr li
    rw [u.1 _ z,eq _ (by omega)]
  intro p
  have q := u.2 p
  rw [show due (width k) (elapsed k-d)=date k-d by unfold date due;omega,eq _ (by omega)] at q
  rw [change,if_neg (by omega)]
  exact q

abbrev count (as es : List Card) := as.length+(es.length+1)

theorem Reset.history (g : State x (start (count as es)) s (as++c::es)
      (deck (width (count as es)))) (h : Reset x (start (count as es)) as es
      (deck (width (count as es))) d r) (l : d≤4323) :
    Trace (editedRun x (start (count as es)) as.length d r)
      0 (date (count as es)) (applyAll false es) := by
  have len : count as es=(as++c::es).length := by simp [count]
  have shift : atSite (start (count as es)) as.length-8695=
      anchor (width (count as es)) es.length := by
    unfold start atSite anchor count;omega
  rw [Reset,shift] at h
  have f := h.key
  have u : rel as.length d≤elapsed as.length+12965 := by unfold rel;omega
  rw [editedRun,←Pine.afterEdit _ _ _ u,
    show elapsed as.length+12965+elapsed es.length=elapsed (count as es) by
      unfold elapsed count;omega] at f
  exact conclude (s:=applyAll s (as++c::es)) (by rw [len] at g ⊢;exact g.trace)
    f.1 f.2 (by unfold rel elapsed count;omega)

theorem State.vetoWriter (g : State x (start (as++c::es).length) s (as++c::es)
    (deck (width (as++c::es).length))) (p : c.use (applyAll s as)=true) :
    Trace (editedRun x (start (as++c::es).length) as.length 0 738)
      0 (date (as++c::es).length) (applyAll false es) := by
  have len : (as++c::es).length=count as es := by simp [count]
  have h := g.writer p
  rw [len] at g h ⊢
  exact h.history g (by decide)

theorem State.vetoChild (g : State x (start (as++c::es).length) s (as++c::es)
    (deck (width (as++c::es).length))) (p : c.use (applyAll s as)=true) :
    Trace (editedRun x (start (as++c::es).length) as.length 98 831)
      0 (date (as++c::es).length) (applyAll false es) := by
  have len : (as++c::es).length=count as es := by simp [count]
  have h := g.child p
  rw [len] at g h ⊢
  exact h.history g (by decide)

end Rule30.HiddenTile.Maple
