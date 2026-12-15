import Rule30.HiddenTileCedarPulse

/-! Infinite renewal of the raw input. Each coordinate of the
installation is fixed by a finite prefix of the control sequence. -/
namespace Rule30.HiddenTile.Cedar
open Fir (view view_run)
open Birch (sameUnder)
open Pine (Below)
open Pine.Stream (laySame putSame)

variable {x y : Row} {j i : Int} {c s : Bool}

theorem pushSame (n : Nat) (p : i<j) (h : ∀ k,i+↑n≤k → k<j-↑n → x k=y k) :
    Spruce.push j n x i=Spruce.push j n y i := by
  induction n generalizing x y with
  | zero =>
    rw [Spruce.push,Spruce.push]
    exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [Spruce.push,Spruce.push]
    apply ih
    intro k q v
    exact putSame (fun a l u => h a (by omega) (by omega))

theorem prepSame (h : ∀ k,i+12958≤k → k<j-8688 → x k=y k) :
    prepare j c x i=prepare j c y i := by
  rw [prepare,prepare]
  apply putSame
  intro u a b
  apply laySame _ b
  intro v p q
  apply pushSame _ (by omega)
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

abbrev Feed := Nat → Bool
def elapsed (k : Nat) := 12958*k

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => prepare 0 (f n) (view (build f (n+1) k) 8688)

theorem stable (f : Feed) (n u v : Nat) (i : Int)
    (l : i<0) (a : -i≤21646*↑u) (b : -i≤21646*↑v) :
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
      exact ih _ _ (8688+k) (by omega) (by omega) (by omega)

def supply (f : Feed) (n : Nat) : Row := fun i =>
  if i<0 then build f n ((-i).toNat/21646+1) i else false

def Aligned (x : Row) (f : Feed) (n : Nat) (s : Bool) :=
  x 0=s ∧ Below x 0 (supply f n)

def evolve (f : Feed) (n : Nat) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => (evolve f n s k ^^ f (n+k))

def orbit (x : Row) (k : Nat) := view (run x (elapsed k)) (-8688*↑k)

variable {f : Feed} {n : Nat}

theorem Aligned.entry (g : Aligned x f n s) :
    Entry x 0 s (f n) (view (supply f (n+1)) 8688) := by
  refine ⟨g.1,?_⟩
  intro i hi
  rw [g.2 _ hi,supply,if_pos hi,build]
  apply prepSame
  intro k l q
  rw [view,view,supply,if_pos (by omega)]
  exact stable _ _ _ _ _ (by omega) (by omega) (by omega)

theorem Aligned.next (g : Aligned x f n s) :
    Aligned (orbit x 1) f (n+1) (s ^^ f n) := by
  have p := g.entry.output
  constructor
  · exact p.1
  intro i hi
  rw [orbit,view,show elapsed 1=12958 from rfl,p.2 _ (by omega),view,
    show 8688+(-8688*↑(1:Nat)+i)=i by omega]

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
    run x (elapsed k) (-8688*↑k+i)=supply f (n+k) i := (g.after k).2 _ l

theorem Aligned.signal (g : Aligned x f n s) (k : Nat) :
    run x (elapsed k) (-8688*↑k)=evolve f n s k := by
  have h := (g.after k).1
  rwa [orbit,view,Int.add_zero] at h

theorem supplied (f : Feed) (n : Nat) : Aligned (supply f n) f n false := by
  exact ⟨by rw [supply,if_neg (by decide)],fun _ _ => rfl⟩

end Rule30.HiddenTile.Cedar
