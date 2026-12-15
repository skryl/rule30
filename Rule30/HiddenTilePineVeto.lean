import Rule30.HiddenTilePineCode

/-! The writer and its generated child can each be changed in a
separate diagnostic orbit. The job emits zero. Every later stage
runs normally from that new selector and the original continuation. -/
namespace Rule30.HiddenTile.Pine
open Fir (view view_history Output History)
open Difference.Pivot (detector Outcome)
open Difference.Pivot.Port (Final contact)
open Alder (change)

def rel (p d : Nat) := elapsed p+5492+d
def site (j : Int) (p r : Nat) := atSite j p-7157+↑r
def editedRun (x : Row) (j : Int) (p d r : Nat) := change x (rel p d) (site j p r)

variable {x y : Row} {s b c : Bool} {j : Int} {d r n t : Nat} {as es : List Job}

theorem transferred
    (p : Output (Reed.history (view (run x 5492) (j-7157)) d r 4323)
      false (view y (j-7157))) :
    let z := change x (5492+d) (j-7157+↑r) 9815
    z (j-7156)=false ∧ Below z (j-7156) y := by
  rw [view_history] at p
  dsimp only
  rw [show (9815:Nat)=5492+4323 from rfl,Alder.resume]
  constructor
  · simpa only [view,show j-7157+1=j-7156 by omega] using p.1
  intro i hi
  have z := p.2 (i-(j-7157)) (by omega)
  simpa only [view,show j-7157+(i-(j-7157))=i by omega] using z

def Reset (x : Row) (j : Int) (as es : List Job) (y : Row) (d r : Nat) :=
  State (editedRun x j as.length d r (elapsed as.length+9815))
    (atSite j as.length-7156) false es y

theorem State.reset (_g : State x j s (as++(c,true)::es) y)
    (p : Output (Reed.history (stage x j as.length) d r 4323)
      false (view (line (atSite j as.length-7156) es y) (atSite j as.length-7157))) :
    Reset x j as es y d r := by
  rw [Reset,editedRun,rel,site,Nat.add_assoc,Alder.resume]
  rw [stage,run_add] at p
  exact transferred p

theorem State.writer (g : State x j s (as++(c,true)::es) y) :
    Reset x j as es y 6 72 := g.reset g.ready.writer

theorem State.child (g : State x j s (as++(c,true)::es) y) :
    Reset x j as es y 790 849 := g.reset g.ready.child

theorem afterEdit (d t u : Nat) (l : d≤t) (j : Int) (x : Row) :
    change x d j (t+u)=run (change x d j t) u := by
  rw [change,change,if_neg (by omega),if_neg (by omega),←run_add,
    show t+u-d=t-d+u by omega]

theorem conclude (g : Final (change x d j (t+69)) false true n b)
    (m : 11*(t+69)+40≤10*n) (l : d≤t)
    (q : ∀i,i<d → ¬detector.fires (run x i)) :
    History (change x d j) b (stop n t) := by
  rw [change,if_neg (by omega),show t+69-d=t-d+69 by omega] at g
  have a := report g (by omega)
  have e : stop n (t-d)=stop n t-d := by unfold stop contact;omega
  have lo : d≤stop n t := by unfold stop contact;omega
  rw [e] at a
  constructor
  · intro i hi
    rw [change]
    split
    · exact q _ (by omega)
    exact a.1 _ (by omega) (by omega)
  have v := a.2
  simp only [Nat.zero_add] at v
  split
  next f =>
    rw [if_pos f] at v
    rw [change,if_neg (by omega)]
    exact v
  next f =>
    rw [if_neg f] at v
    intro i hi
    rw [change,if_neg (by omega)]
    exact v _ (by omega)

abbrev count (as es : List Job) := as.length+(es.length+1)

theorem Reset.history (g : State x (start (count as es)) s (as++(c,true)::es)
      (deck (width (count as es)))) (h : Reset x (start (count as es)) as es
      (deck (width (count as es))) d r) (l : d≤4323) :
    History (editedRun x (start (count as es)) as.length d r)
      (result false es) (date (count as es)) := by
  have len : count as es=(as++(c,true)::es).length := by simp [count]
  have shift : atSite (start (count as es)) as.length-7156=
      anchor (width (count as es)) es.length := by
    unfold start atSite anchor count;omega
  rw [Reset,shift] at h
  have f := h.final
  have u : rel as.length d≤elapsed as.length+9815 := by unfold rel;omega
  rw [editedRun,←afterEdit _ _ _ u,
    show elapsed as.length+9815+(elapsed es.length+69)=elapsed (count as es)+69 by
      unfold elapsed count;omega] at f
  apply conclude f (size _) (by unfold rel elapsed count;omega)
  intro i hi
  rw [len] at g
  exact g.quiet (by unfold rel elapsed at hi
                    unfold date stop contact elapsed
                    rw [List.length_append,List.length_cons]
                    omega)

theorem State.vetoWriter (g : State x (start (as++(c,true)::es).length) s (as++(c,true)::es)
    (deck (width (as++(c,true)::es).length))) :
    History (editedRun x (start (as++(c,true)::es).length) as.length 6 72)
      (result false es) (date (as++(c,true)::es).length) := by
  have len : (as++(c,true)::es).length=count as es := by simp [count]
  have h := g.writer
  rw [len] at g h ⊢
  exact h.history g (by decide)

theorem State.vetoChild (g : State x (start (as++(c,true)::es).length) s (as++(c,true)::es)
    (deck (width (as++(c,true)::es).length))) :
    History (editedRun x (start (as++(c,true)::es).length) as.length 790 849)
      (result false es) (date (as++(c,true)::es).length) := by
  have len : (as++(c,true)::es).length=count as es := by simp [count]
  have h := g.child
  rw [len] at g h ⊢
  exact h.history g (by decide)

end Rule30.HiddenTile.Pine
