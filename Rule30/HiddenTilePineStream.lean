import Rule30.HiddenTilePineLiteral
import Rule30.HiddenTileBirchFeed

/-! Each initial coordinate of a stream needs only finitely many
jobs. After a job, the physical selector comes to the next
installation. No fresh bit is inserted during the evolution. -/
namespace Rule30.HiddenTile.Pine.Stream
open Fir (view view_run)
open Birch (sameUnder)

variable {x y : Row} {j i : Int} {d c b s : Bool}

theorem putSame (h : ∀ k,i+1≤k → k<j-1 → x k=y k) :
    put j d x i=put j d y i := by
  rw [put,put]
  split
  · exact sameUnder _ _ _ _ (by omega) (fun k l u => h k (by omega) u)
  rfl

theorem laySame (n : Nat) (p : i<j) (h : ∀ k,i+↑n≤k → k<j-↑n → x k=y k) :
    lay j n x i=lay j n y i := by
  induction n generalizing x y with
  | zero =>
    rw [lay,lay]
    exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [lay,lay]
    apply ih
    intro k q v
    exact putSame (fun a l u => h a (by omega) (by omega))

theorem liftSame (h : ∀ k,i+5492≤k → k<j-5492 → x k=y k) :
    lift j c x i=lift j c y i := by
  rw [lift,lift]
  apply putSame
  intro r g q
  exact laySame _ q (fun k l u => h _ (by omega) (by omega))

theorem prepSame (h : ∀ k,i+9815≤k → k<j-7156 → x k=y k) :
    prepare j c b x i=prepare j c b y i := by
  rw [prepare,prepare]
  apply liftSame
  intro r g _
  rw [template,template]
  split
  · apply sameUnder _ _ _ _ (by omega)
    intro m p _
    rw [Fir.tail,Fir.tail]
    split
    · exact sameUnder _ _ _ _ (by omega) (fun k u l => h _ (by omega) (by omega))
    rfl
  rfl

abbrev Feed := Nat → Job

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => prepare 0 (f n).1 (f n).2 (view (build f (n+1) k) 7156)

theorem stable (f : Feed) (n u v : Nat) (i : Int)
    (l : i<0) (a : -i≤16971*↑u) (b : -i≤16971*↑v) :
    build f n u i=build f n v i := by
  induction u generalizing n v i with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      apply prepSame
      intro k p q
      exact ih _ _ (7156+k) (by omega) (by omega) (by omega)

def supply (f : Feed) (n : Nat) : Row := fun i =>
  if i<0 then build f n ((-i).toNat/16971+1) i else false

def Aligned (x : Row) (f : Feed) (n : Nat) (s : Bool) :=
  x 0=s ∧ Below x 0 (supply f n)

def evolve (f : Feed) (n : Nat) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => update (evolve f n s k) (f (n+k))

def orbit (x : Row) (k : Nat) := view (run x (elapsed k)) (-7156*↑k)

variable {f : Feed} {n : Nat}

theorem Aligned.entry (g : Aligned x f n s) :
    Entry x 0 s (f n).1 (f n).2 (view (supply f (n+1)) 7156) := by
  refine ⟨g.1,?_⟩
  intro i hi
  rw [g.2 _ hi,supply,if_pos hi,build]
  apply prepSame
  intro k l q
  rw [view,view,supply,if_pos (by omega)]
  exact stable _ _ _ _ _ (by omega) (by omega) (by omega)

theorem Aligned.next (g : Aligned x f n s) :
    Aligned (orbit x 1) f (n+1) (update s (f n)) := by
  have p := g.entry.output
  constructor
  · exact p.1
  intro i hi
  rw [orbit,view,show elapsed 1=9815 from rfl,p.2 _ (by omega),view,
    show 7156+(-7156*↑(1:Nat)+i)=i by omega]

theorem orbit_succ (x : Row) (k : Nat) : orbit x (k+1)=orbit (orbit x k) 1 := by
  rw [orbit,orbit,orbit,view_run,←run_add,show elapsed (k+1)=elapsed k+elapsed 1 by
    unfold elapsed;omega]
  funext i
  rw [view,view,view]
  congr 1;omega

theorem Aligned.after (g : Aligned x f n s) (k : Nat) :
    Aligned (orbit x k) f (n+k) (evolve f n s k) := by
  induction k with
  | zero =>
    rw [show orbit x 0=x by funext i;simp [orbit,view,elapsed,run]]
    exact g
  | succ k ih =>
    rw [orbit_succ,evolve]
    exact ih.next

theorem Aligned.returned (g : Aligned x f n s) (k : Nat) (i : Int) (l : i<0) :
    run x (elapsed k) (-7156*↑k+i)=supply f (n+k) i := (g.after k).2 _ l

theorem Aligned.signal (g : Aligned x f n s) (k : Nat) :
    run x (elapsed k) (-7156*↑k)=evolve f n s k := by
  have h := (g.after k).1
  rwa [orbit,view,Int.add_zero] at h

theorem supplied (f : Feed) (n : Nat) : Aligned (supply f n) f n false := by
  exact ⟨by rw [supply,if_neg (by decide)],fun _ _ => rfl⟩

end Rule30.HiddenTile.Pine.Stream
