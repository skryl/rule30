import Rule30.HiddenTileBirchTail

/-! Ultimately periodic streams of fresh Queue jobs give genuine
indefinite rearming, still using ordinary periodic exteriors.
Only the first job varies for a given pair of exterior periods. -/
namespace Rule30.HiddenTile.Birch

def Repeats (f : Feed) (n p : Nat) :=
  0<p ∧ ∀ i,n≤i → f (i+p)=f i

variable {f : Feed} {x : Row} {n p a : Nat}

theorem Repeats.grown (g : Repeats f n p) (k i : Nat) (l : n≤i) :
    grow f (i+p) k=grow f i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [grow,grow,g.2 _ l,show i+p+1=i+1+p by omega,ih _ (by omega)]

theorem Repeats.same (g : Repeats f n p) :
    supply f (n+p)=supply f n := by
  funext i
  rw [supply,supply,g.grown _ n (by omega)]

theorem Repeats.returns (g : Repeats f n p) (s : Aligned x f 0) :
    Returns x (period*n) (period*p) := by
  have z (j : Nat) (i : Int) (l : i≤0) :
      run x (period*j) i=supply f j i := by
    have v := s.later j
    rw [Nat.zero_add] at v
    exact v i (by omega)
  intro i l
  rw [←Nat.mul_add,z _ _ l,z _ _ l,g.same]

theorem Repeats.exterior (g : Repeats f n p) :
    ∃ a d,0<d ∧ a+d≤2^(2*(period*n+period*p)) ∧ Exterior (supply f 0) a d :=
  (g.returns (live f 0)).exterior (Nat.mul_pos (by decide) g.1)

def firstJob (w : List Bool) : Job := (w.head?.getD false,w[1]?.getD false)

def prepend (e : Job) (f : Feed) : Feed
  | 0 => e
  | k+1 => f k

theorem Repeats.prepend (g : Repeats f n p) (e : Job) :
    Repeats (Birch.prepend e f) (n+1) p := by
  refine ⟨g.1,?_⟩
  intro i l
  cases i with
  | zero => omega
  | succ i =>
    rw [show i+1+p=i+p+1 by omega,Birch.prepend,Birch.prepend,g.2 i (by omega)]

theorem skip (f : Feed) (e : Job) :
    supply (prepend e f) 1=supply f 0 := by
  have h (k n : Nat) : grow (prepend e f) (n+1) k=grow f n k := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => rw [grow,grow,prepend,ih]
  funext i
  rw [supply,supply,h _ 0]

theorem below (f : Feed) (e : Job) (i : Int) (l : i<45) :
    supply (prepend e f) 0 i=supply (prepend (false,false) f) 0 i := by
  rw [(live _ 0).ready i (by omega),(live (prepend (false,false) f) 0).ready i (by omega)]
  rw [plant,plant,skip,skip]
  split
  · rfl
  exact Reed.sameLow e.1 e.2 i l

def baseFeed (f : Feed) := prepend (false,false) f

def loopCode (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => supply (baseFeed f) 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+4789) => supply (prepend (firstJob w) f) 0 (-↑a+↑i.val)

theorem loopRow {d : Nat} (l : 0<d) (e : Exterior (supply (baseFeed f) 0) a d)
    (w : List Bool) :
    Aligned ((loopCode f a d l).row w) (prepend (firstJob w) f) 0 := by
  intro i h
  rw [Encoding.row]
  dsimp only [loopCode]
  split
  · rename_i z
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega,below _ _ _ (by omega)]
    rfl
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  rename_i u
  rw [List.length_ofFn] at u
  omega

theorem rearm (g : Repeats f n p) :
    ∃ a d,∃ l : 0<d, a+d≤2^(2*(period*(n+1)+period*p)) ∧
      ∀ w,Aligned ((loopCode f a d l).row w) (prepend (firstJob w) f) 0 := by
  obtain ⟨b,d,l,h,e⟩ := (g.prepend (false,false)).exterior
  exact ⟨b,d,l,h,fun w => loopRow l e w⟩

end Rule30.HiddenTile.Birch
