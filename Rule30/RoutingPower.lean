import Rule30.Routing

/-!
The two instructions generate exactly 192 transformations of the raw
three-bit register. In coordinates (A,B XOR (A AND D),D), each operation
toggles or preserves A, applies the same invertible binary matrix to the
remaining pair, then adds an offset chosen by the original A.
-/
namespace Rule30.Routing.Triple
abbrev Pair := Bool × Bool

def basis (a : Bool) (x : Pair) : Pair := (x.1 ^^ (a && x.2), x.2)
def add (x y : Pair) : Pair := (x.1 ^^ y.1, x.2 ^^ y.2)

def linear (m : Fin 6) (x : Pair) : Pair :=
  let (b,d) := x
  match m.val with
  | 0 => (b,d)
  | 1 => (b,d ^^ b)
  | 2 => (b ^^ d,d)
  | 3 => (d,b)
  | 4 => (d,b ^^ d)
  | _ => (b ^^ d,b)

def effect (flip : Bool) (m : Fin 6) (low high : Pair) (s : State) : State :=
  let a := s.1 ^^ flip
  let z := linear m (basis s.1 s.2)
  (a,basis a (add z (if s.1 then high else low)))

private def combine (c : Bool) (m : Fin 6) : Fin 6 :=
  match m.val with
  | 0 => if c then 2 else 1
  | 1 => if c then 5 else 0
  | 2 => if c then 0 else 4
  | 3 => if c then 4 else 5
  | 4 => if c then 3 else 2
  | _ => if c then 1 else 3

private def offset (c : Bool) (m : Fin 6) (low high : Pair) (a : Bool) : Pair :=
  let x := act c (a,false,false)
  add (linear m (basis x.1 x.2)) (if x.1 then high else low)

set_option maxHeartbeats 3000000 in
private theorem prepend (c e : Bool) (m : Fin 6) (l h : Pair) (s : State) :
    effect e m l h (act c s) =
      effect (c ^^ e) (combine c m) (offset c m l h false) (offset c m l h true) s := by
  obtain ⟨a,b⟩ := l
  obtain ⟨d,f⟩ := h
  obtain ⟨x,y,z⟩ := s
  decide +revert +kernel

theorem normal (cs : List Bool) : ∃ e m l h,
    ∀ s, processor.result cs s = effect e m l h s := by
  induction cs with
  | nil =>
    refine ⟨false,0,(false,false),(false,false),?_⟩
    rintro ⟨a,b,d⟩
    decide +revert
  | cons c cs ih =>
    obtain ⟨e,m,l,h,ok⟩ := ih
    refine ⟨c ^^ e,combine c m,offset c m l h false,offset c m l h true,?_⟩
    intro s
    change processor.result cs (act c s) = _
    rw [ok,prepend]

/-- The two branches recover their offsets from zero, and the low
branch determines both columns of the common matrix. -/
private def recover (f : State → State) : Bool × Pair × Pair × Pair × Pair :=
  let output (a b d : Bool) := f (a,b,d)
  let z (a b d : Bool) := basis (output a b d).1 (output a b d).2
  let l := z false false false
  ((output false false false).1,l,z true false false,
    add l (z false true false),add l (z false false true))

private theorem recovered (e : Bool) (m : Fin 6) (l h : Pair) :
    recover (effect e m l h) = (e,l,h,linear m (true,false),linear m (false,true)) := by
  obtain ⟨a,b⟩ := l
  obtain ⟨c,d⟩ := h
  decide +revert +kernel

theorem distinct (e f : Bool) (m n : Fin 6) (l h u v : Pair)
    (same : ∀ s, effect e m l h s = effect f n u v s) :
    e = f ∧ m = n ∧ l = u ∧ h = v := by
  have eq := congrArg recover (funext same)
  rw [recovered,recovered] at eq
  have columns (i j : Fin 6) :
      (linear i (true,false),linear i (false,true)) =
      (linear j (true,false),linear j (false,true)) → i = j := by decide +revert
  exact ⟨congrArg Prod.fst eq,columns _ _ (congrArg (fun r => r.2.2.2) eq),
    congrArg (fun r => r.2.1) eq,congrArg (fun r => r.2.2.1) eq⟩

/-- The first program selects the flip and linear part, with zero offsets.
The second adds the two offsets independently. -/
private def matrixCode (e : Bool) (m : Fin 6) : List Bool :=
  match e, m.val with
  | false, 0 => []
  | false, 1 => [true,false,false,true,false,true,false,true,false,false,true,false,true]
  | false, 2 => [false,false,true,false,false,false,true,false,true,false,true]
  | false, 3 => [false,true,false,false,true,false,true,false,true,false,false]
  | false, 4 => [true,false,true,false]
  | false, _ => [false,false,false,true,false,false,false,true]
  | true, 0 => [true,false,true,false,true,false]
  | true, 1 => [false,false,true,false,false,false,true,false,true,false,false]
  | true, 2 => [false,true,false,false,true,false,true,false,true,false,false,true,false]
  | true, 3 => [false,true,false,true,false,true,false,false,true,false,true]
  | true, 4 => [false,false,false,true]
  | true, _ => [true,false]

private def addCode (low high : Pair) : List Bool :=
  match low, high with
  | (false,false), (false,false) => []
  | (false,false), (false,true) => [false,false]
  | (false,false), (true,false) => [true,false,false,false,true,false,false,true,false,true]
  | (false,false), (true,true) => [false,false,true,false,false,false,true,false,false,true,false,true]
  | (false,true), (false,false) => [false,false,false,true,false,false,true,false,true,false,false,true]
  | (false,true), (false,true) => [false,true,false,false,true,false,true,false,false,true]
  | (false,true), (true,false) => [false,true,false,true,false,false,true,false,true,false,true,false,false,true]
  | (false,true), (true,true) => [false,true,false,false,true,false,true,false,true,false,false,true,false,true]
  | (true,false), (false,false) => [false,false,false,true,false,false,true,false]
  | (true,false), (false,true) => [false,true,false,false,true,false]
  | (true,false), (true,false) => [false,true,false,true,false,false,true,false,true,false]
  | (true,false), (true,true) => [false,false,false,true,false,true,false,false,true,false,true,false]
  | (true,true), (false,false) => [true,false,false,true]
  | (true,true), (false,true) => [false,false,true,false,false,true]
  | (true,true), (true,false) => [true,false,true,false,false,true,false,true]
  | (true,true), (true,true) => [false,false,true,false,true,false,false,true,false,true]

def compile (e : Bool) (m : Fin 6) (l h : Pair) :=
  matrixCode e m ++ if e then addCode h l else addCode l h

private theorem matrix (e : Bool) (m : Fin 6) (s : State) :
    processor.result (matrixCode e m) s = effect e m (false,false) (false,false) s := by
  obtain ⟨a,b,d⟩ := s
  decide +revert +kernel

private theorem plus (l h : Pair) (s : State) :
    processor.result (addCode l h) s = effect false 0 l h s := by
  obtain ⟨a,b,d⟩ := s
  obtain ⟨u,v⟩ := l
  obtain ⟨w,x⟩ := h
  decide +revert +kernel

private theorem compose (e : Bool) (m : Fin 6) (l h : Pair) (s : State) :
    effect false 0 (if e then h else l) (if e then l else h)
      (effect e m (false,false) (false,false) s) = effect e m l h s := by
  obtain ⟨a,b,d⟩ := s
  obtain ⟨u,v⟩ := l
  obtain ⟨w,x⟩ := h
  decide +revert +kernel

theorem realize (e : Bool) (m : Fin 6) (l h : Pair) (s : State) :
    processor.result (compile e m l h) s = effect e m l h s := by
  unfold compile Processor.result
  rw [List.foldl_append]
  change processor.result (if e then addCode h l else addCode l h)
    (processor.result (matrixCode e m) s) = _
  rw [matrix]
  cases e <;> simp only [if_true, Bool.false_eq_true, if_false] <;> rw [plus] <;> exact compose _ m l h s

end Rule30.Routing.Triple
