import Rule30.Quad.GliderSeed

/-!
The same machine invariant also holds for an arbitrary infinite
instruction stream. Every site is prepared from a finite prefix.
Such a stream need not have a periodic left background. The separate
finite-program result in GliderSeed uses two fixed backgrounds.
-/
namespace Rule30.Quad.Glider.Courier
open Ruler

abbrev Program := Nat → Op

def tail (f : Program) : Program := fun i => f (i+1)

def partialRow (j : Int) (f : Program) : Nat → Row
  | 0 => face j identity
  | n+1 => rewind (face j (f 0)) (partialRow (j-48) (tail f) n) (j-48) 33

def depth (j i : Int) := (j+47-i).toNat/48

def tape (j : Int) (f : Program) : Row := fun i => partialRow j f (depth j i) i

def acc (f : Program) (q : Bool) : Nat → Bool
  | 0 => q
  | n+1 => (f n).eval (acc f q n)

variable {x y z : Row} {j k : Int} {q : Bool} {f : Program} {m n : Nat}

private theorem pullAbove (h : ∀ i≥k,y i=z i) (x : Row) (j : Int) :
    ∀ i≥k,pull x y j i=pull x z j i := by
  have e (n : Nat) (hn : k≤j-↑n) : scan x y j n=scan x z j n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [scan,scan,h _ hn,ih (by omega)]
  intro i hi
  rw [pull,pull]
  by_cases w : i<j
  · rw [if_pos w,if_pos w,e _ (by omega)]
  rw [if_neg w,if_neg w]

private theorem rewindAbove (h : ∀ i≥k,y i=z i) (x : Row) (j : Int) (t : Nat) :
    ∀ i≥k,rewind x y j t i=rewind x z j t i := by
  induction t generalizing x with
  | zero =>
    intro i hi
    rw [rewind,rewind,paste,paste,h i hi]
  | succ t ih =>
    rw [rewind,rewind]
    exact pullAbove (ih _) _ _

theorem stable (j : Int) (f : Program) (h : n≤m) :
    ∀ i≥endpoint j n,partialRow j f m i=partialRow j f n i := by
  induction n generalizing m f j with
  | zero =>
    intro i hi
    cases m with
    | zero => rfl
    | succ m =>
      unfold endpoint at hi
      rw [partialRow,partialRow,rewind_high _ _ _ _ _ (by omega),face,face,
        if_neg (by omega),if_neg (by omega)]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [partialRow,partialRow,show endpoint j (n+1)=endpoint (j-48) n by unfold endpoint;omega]
      exact rewindAbove (ih _ _ (by omega)) _ _ _

theorem determined (h : endpoint j n≤k) : tape j f k=partialRow j f n k := by
  have d : endpoint j (depth j k)≤k := by unfold endpoint depth;omega
  rw [tape]
  by_cases e : n≤depth j k
  · exact stable j f e _ h
  exact (stable j f (Nat.le_of_not_le e) _ d).symm

theorem tape_eq (j : Int) (f : Program) :
    tape j f=rewind (face j (f 0)) (tape (j-48) (tail f)) (j-48) 33 := by
  funext i
  let n := depth j i
  have a : endpoint j (n+1)≤i := by unfold endpoint n depth;omega
  rw [determined a,partialRow]
  have w : ∀ k≥i,partialRow (j-48) (tail f) n k=tape (j-48) (tail f) k :=
    fun k hk => (determined (by unfold endpoint at *;omega)).symm
  exact rewindAbove w _ _ _ i (Int.le_refl _)

structure Stream (x : Row) (j : Int) (q : Bool) (f : Program) : Prop where
  port : Port x j q
  ready : Below x (tape j f) j

theorem Stream.head (h : Stream x j q f) : At x j (f 0) := by
  intro i hi
  rw [h.ready _ (by omega),tape_eq,rewind_high _ _ _ _ _ (by omega),face,
    if_pos (by omega),show (j-48+↑i-(j-48)).toNat=i by omega]

theorem Stream.next (h : Stream x j q f) :
    Stream (frame x 33) (j-48) ((f 0).eval q) (tail f) := by
  have p : Port (tape j f) j false := by
    intro i hi
    rw [tape_eq,rewind_high _ _ _ _ _ (by omega),face,if_neg (by omega),
      show (j+↑i-j).toNat=i by omega]
  have e := (h.port.separate p h.ready).mono (k:=j-48) (by omega)
  refine ⟨h.head.execute h.port,?_⟩
  intro i hi
  rw [e i hi,tape_eq j]
  exact rewind_low _ _ _ _ _ hi

theorem Stream.visits (h : Stream x j q f) (i : Nat) :
    Stream (frame x (33*i)) (endpoint j i) (acc f q i) (fun k => f (i+k)) := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,origin,show endpoint j 0=j by unfold endpoint;omega,
      show (fun k => f (0+k))=f by funext;rw [Nat.zero_add],acc]
    exact h
  | succ i ih =>
    rw [show 33*(i+1)=33*i+33 by omega,add,
      show endpoint j (i+1)=endpoint j i-48 by unfold endpoint;omega,acc,
      show (fun k => f (i+1+k))=tail (fun k => f (i+k)) by
        funext k;unfold tail;rw [show i+1+k=i+(k+1) by omega]]
    exact ih.next

def stream (f : Program) (a b : Bool) := pull (source 0 a b) (tape 0 f) 0

theorem stream_ready (f : Program) (a b : Bool) :
    Stream (frame (stream f a b) 1) 0 (!(a || b)) f := by
  have p := (launch 0 [] a b).port
  refine ⟨?_,pull_low _ _ _⟩
  have eq : ∀ i≥0,stream f a b i=initial 0 [] a b i := by
    intro i hi
    rw [stream,initial,pull_high _ _ _ _ hi,pull_high _ _ _ _ hi]
  intro i hi
  rw [Ruler.same eq 1 _ (by omega)]
  exact p i hi

private theorem observation {t s : Nat} {u v : Int} {z : Bool}
    (h : run x t u=z) (time : t=s) (site : u=v) : run x s v=z := by
  rwa [←time,←site]

/-- Four observations of the data path on an ordinary orbit.
The data and output appear at the same physical site, two ticks apart. -/
theorem stream_physical (f : Program) (a b : Bool) (i : Nat) :
    let x := stream f a b
    let r := acc f (!(a || b)) i
    run x (1+33*i) (46-15*↑i)=r ∧
    run x (32+33*i) (31-15*↑i)=(f i).data ∧
    run x (33+33*i) (32-15*↑i)=((f i).data ^^ r) ∧
    run x (34+33*i) (31-15*↑i)=(f i).eval r := by
  have h := (stream_ready f a b).visits i
  have u := h.port.bit
  obtain ⟨_,v,_,_,w,s⟩ := h.head.gate h.port
  rw [←add] at u
  rw [←add,←add] at v w s
  unfold frame endpoint at u v w s
  simp only [Nat.add_zero] at v w s
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact observation u (by omega) (by omega)
  · exact observation v (by omega) (by omega)
  · exact observation w (by omega) (by omega)
  exact observation s (by omega) (by omega)

end Rule30.Quad.Glider.Courier
