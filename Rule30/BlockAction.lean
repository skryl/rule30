import Rule30.Front

/-!
Exact two-neighbor block arrays. A cell of the source machine is a
fixed-width binary tile and every concatenation of tiles must evolve
correctly, including the tile boundaries. This leaves moving readers,
partial decoders and more general spatial invariants open.
-/
namespace Rule30.BlockAction

variable {α : Type} {w : Nat} {hw : 0 < w} {code : α → Fin w → Bool}
variable {f : α → α → α} {T : Nat} {s : Int}

/-- A complete source update is read at offset s in the physical row.
The first argument of f is the previous tile and the second is the
current tile. -/
structure Exact (hw : 0 < w) (code : α → Fin w → Bool)
    (f : α → α → α) (T : Nat) (s : Int) : Prop where
  inj : ∀ {a b}, code a = code b → a = b
  evolve : ∀ (x : Int → α) (i : Int), run (blockEncode hw code x) T (i+s) =
    blockEncode hw code (fun j => f (x (j-1)) (x j)) i

/-- The last difference of two tiles, measured from the left. -/
def Last (code : α → Fin w → Bool) (a b : α) (k : Fin w) :=
  code a k ≠ code b k ∧ ∀ j > k, code a j = code b j

def Separates (f : α → α → α) := ∀ c a b, a ≠ b → f a c ≠ f b c

def Preserves (code : α → Fin w → Bool) (g : α → α) :=
  ∀ {a b k}, Last code a b k → Last code (g a) (g b) k

variable {a b c : α} {i j k : Fin w}

theorem Last.ne (h : Last code a b k) : a ≠ b := by
  intro eq
  exact h.1 (by rw [eq])

theorem Last.symm (h : Last code a b k) : Last code b a k :=
  ⟨Ne.symm h.1, fun r hr => (h.2 r hr).symm⟩

theorem Last.unique (h : Last code a b i) (g : Last code a b j) : i = j := by
  have l : ¬(i < j) := fun lt => g.1 (h.2 _ lt)
  have r : ¬(j < i) := fun lt => h.1 (g.2 _ lt)
  omega

private theorem extrema (P : Fin w → Prop) (h : ∃ k, P k) :
    (∃ i, P i ∧ ∀ k, P k → i ≤ k) ∧ (∃ j, P j ∧ ∀ k, P k → k ≤ j) := by
  have descend (n : Nat) (x : Fin w) (hx : P x) (hn : x.val ≤ n) :
      ∃ i, P i ∧ ∀ k, P k → i ≤ k := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      by_cases small : ∃ y < x, P y
      · obtain ⟨y,hy,py⟩ := small
        exact ih y.val (by omega) y py (by omega)
      · refine ⟨x,hx,fun k hk => ?_⟩
        have miss : ¬k < x := fun lt => small ⟨k,lt,hk⟩
        omega
  have ascend (n : Nat) (x : Fin w) (hx : P x) (hn : w-x.val ≤ n) :
      ∃ i, P i ∧ ∀ k, P k → k ≤ i := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      by_cases big : ∃ y > x, P y
      · obtain ⟨y,hy,py⟩ := big
        exact ih (w-y.val) (by omega) y py (by omega)
      · refine ⟨x,hx,fun k hk => ?_⟩
        have miss : ¬x < k := fun lt => big ⟨k,lt,hk⟩
        omega
  obtain ⟨k, hk⟩ := h
  exact ⟨descend k.val k hk (by omega),ascend (w-k.val) k hk (by omega)⟩

theorem Exact.last (e : Exact hw code f T s) (ab : a ≠ b) :
    ∃ k, Last code a b k := by
  have differs : ∃ k, code a k ≠ code b k := by
    apply Classical.byContradiction
    intro no
    exact ab (e.inj (funext (fun k => Classical.byContradiction fun ne => no ⟨k,ne⟩)))
  obtain ⟨k,hk,hi⟩ := (extrema _ differs).2
  refine ⟨k,hk,fun j hj => ?_⟩
  exact Classical.byContradiction fun ne => by have := hi j ne; omega

private theorem aligned (x : Int → α) (q : Int) (k : Fin w) :
    blockEncode hw code x (k.val+w*q) = code (x q) k := by
  have pos : 0 < (w : Int) := by omega
  unfold blockEncode
  simp only [Int.add_mul_ediv_left _ _ (by omega : (w:Int) ≠ 0),
    Int.ediv_eq_zero_of_lt (by omega : (0:Int) ≤ k.val) (by omega : (↑k.val:Int) < w),
    Int.zero_add, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega : (0:Int) ≤ k.val) (by omega : (↑k.val:Int) < w)]
  congr 1

private theorem end_at (x y : Int → α) (q : Int) (h : Last code (x q) (y q) k)
    (right : ∀ r > q, x r = y r) :
    Rightmost (blockEncode hw code x) (blockEncode hw code y) ((k.val:Int)+w*q) := by
  constructor
  · rw [aligned, aligned]
    exact h.1
  intro r hr
  let u := r / (w:Int)
  let v : Fin w := ⟨(r%(w:Int)).toNat, by
    have := Int.emod_lt_of_pos r (show 0 < (w:Int) by omega); omega⟩
  have eq : r = (v.val:Int)+w*u := by
    have := Int.emod_nonneg r (show (w:Int) ≠ 0 by omega)
    have e := Int.ediv_add_emod r w
    change r = ↑(r%(w:Int)).toNat + ↑w * (r / ↑w)
    omega
  rw [eq, aligned, aligned]
  by_cases high : q < u
  · rw [right u high]
  by_cases same : u = q
  · rw [same] at eq ⊢
    exact h.2 v (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show u ≤ q-1 by omega)
    (show (0:Int) ≤ w by omega)
  rw [Int.mul_sub, Int.mul_one] at this
  omega

/-- One isolated symbol change can influence only its own output tile and
the following one. The physical propagation speed tells which of these
contains the last difference and the precise offset inside it. -/
theorem Exact.position (e : Exact hw code f T s) (h : Last code a b k) (u v : α) :
    ∃ j : Fin w,
      (Last code (f a v) (f b v) j ∧ (j.val : Int)+w = k.val+T-s) ∨
      (f a v = f b v ∧ Last code (f u a) (f u b) j ∧ (j.val : Int) = k.val+T-s) := by
  let X (p : α) (i : Int) := if i = 0 then p else if i = 1 then v else u
  let Y (p : α) (i : Int) := f (X p (i-1)) (X p i)
  have h₀ : Rightmost (blockEncode hw code (X a)) (blockEncode hw code (X b)) k.val := by
    simpa using (end_at (hw := hw) (X a) (X b) 0 (k := k) (code := code)
      (by simpa [X] using h) (fun r hr => by simp [X,show r ≠ 0 by omega]))
  have after := h₀.after T
  have lo : Rightmost (blockEncode hw code (Y a)) (blockEncode hw code (Y b))
      (↑k.val+↑T-s) := by
    constructor
    · have := after.1
      rw [← Int.sub_add_cancel (↑k.val+↑T) s,e.evolve,e.evolve] at this
      exact this
    · intro i hi
      have := after.2 (i+s) (by omega)
      rw [e.evolve,e.evolve] at this
      exact this
  have tail (r : Int) (hr : r > 1) : Y a r = Y b r := by
    simp [Y,X,show r ≠ 0 by omega,show r-1 ≠ 0 by omega]
  have first (p : α) : Y p 0 = f u p := by simp [Y,X]
  have second (p : α) : Y p 1 = f p v := by simp [Y,X]
  by_cases eq : f a v = f b v
  · have rest (r : Int) (hr : r > 0) : Y a r = Y b r := by
      by_cases one : r = 1
      · rw [one,second,second,eq]
      exact tail r (by omega)
    have ne : Y a 0 ≠ Y b 0 := by
      intro same
      have all : Y a = Y b := by
        funext r
        by_cases neg : r < 0
        · simp [Y,X,show r ≠ 0 by omega,show r-1 ≠ 0 by omega]
        by_cases zero : r = 0
        · exact zero.symm ▸ same
        exact rest r (by omega)
      exact lo.1 (by rw [all])
    obtain ⟨j,hj⟩ := e.last ne
    have pos := (end_at (Y a) (Y b) 0 hj rest).unique lo
    rw [first,first] at hj
    exact ⟨j,Or.inr ⟨eq,hj,by simpa using pos⟩⟩
  · obtain ⟨j,hj⟩ := e.last eq
    have h' : Last code (Y a 1) (Y b 1) j := by rw [second,second]; exact hj
    have pos := (end_at (Y a) (Y b) 1 h' tail).unique lo
    exact ⟨j,Or.inl ⟨hj,by simpa using pos⟩⟩

private def occurs (code : α → Fin w → Bool) (k : Fin w) := ∃ a b, Last code a b k

/-- Nontrivial tiles can move by at most one tile relative to the front. -/
theorem Exact.bounds (e : Exact hw code f T s) (ab : a ≠ b) :
    0 ≤ (T:Int)-s ∧ (T:Int)-s ≤ w := by
  obtain ⟨k,hk⟩ := e.last ab
  obtain ⟨⟨i,⟨u,v,h⟩,min⟩,⟨j,⟨y,z,g⟩,max⟩⟩ :=
    extrema (occurs code) ⟨k,a,b,hk⟩
  constructor
  · obtain ⟨n,⟨l,eq⟩|⟨_,l,eq⟩⟩ := e.position h a b
    all_goals have := min n ⟨_,_,l⟩; omega
  · obtain ⟨n,⟨l,eq⟩|⟨_,l,eq⟩⟩ := e.position g a b
    all_goals have := max n ⟨_,_,l⟩; omega

theorem Exact.speed (e : Exact hw code f T s) (ab : a ≠ b) :
    Separates f ↔ (T:Int)-s = w := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := e.last ab
    obtain ⟨i,⟨u,v,l⟩,min⟩ := (extrema (occurs code) ⟨k,a,b,hk⟩).1
    obtain ⟨j,⟨u',eq⟩|⟨same,_⟩⟩ := e.position l a b
    · have := min j ⟨_,_,u'⟩
      have := (e.bounds ab).2
      omega
    exact False.elim (h b u v l.ne same)
  · intro hs v x y ne
    obtain ⟨k,hk⟩ := e.last ne
    obtain ⟨j,⟨l,_⟩|⟨_,_,eq⟩⟩ := e.position hk a v
    · exact l.ne
    omega

/-- At an intermediate velocity, the last differences on either side of
the cut independently select two pairs of distinct outputs. In particular,
binary and ternary alphabets admit no such intermediate velocity. -/
theorem Exact.fractional (e : Exact hw code f T s) (ab : a ≠ b)
    (pos : 0 < (T:Int)-s) (small : (T:Int)-s < w) :
    ∃ p q r z : α, p ≠ q ∧ r ≠ z ∧ p ≠ r ∧ p ≠ z ∧ q ≠ r ∧ q ≠ z := by
  obtain ⟨k,hk⟩ := e.last ab
  obtain ⟨⟨i,⟨u,v,h⟩,min⟩,⟨j,⟨x,y,g⟩,max⟩⟩ :=
    extrema (occurs code) ⟨k,a,b,hk⟩
  have hi (z : α) : ∃ n : Fin w, Last code (f x z) (f y z) n ∧
      (n.val:Int) < T-s := by
    obtain ⟨n,⟨l,eq⟩|⟨_,l,eq⟩⟩ := e.position g a z
    · exact ⟨n,l,by omega⟩
    have := max n ⟨_,_,l⟩
    omega
  obtain ⟨m,⟨l,eq⟩|⟨_,l,eq⟩⟩ := e.position h x b
  · have := min m ⟨_,_,l⟩
    omega
  obtain ⟨p,hp,lp⟩ := hi u
  obtain ⟨q,hq,lq⟩ := hi v
  have ep := hp.2 m (by omega)
  have eq' := hq.2 m (by omega)
  refine ⟨f x u, f y u, f x v, f y v, hp.ne, hq.ne, l.ne,?_,?_,?_⟩
  · exact fun z => l.1 (by rw [z,eq'])
  · exact fun z => l.1 (by rw [ep,z])
  · exact fun z => l.1 (by rw [ep,z,eq'])

/-- At speed one, the previous tile has no effect. Each current symbol
is permuted by itself. -/
theorem Exact.front (e : Exact hw code f T s) (hs : (T:Int)-s = 0) :
    (∀ a b c, f a c = f b c) ∧ (∀ u, Preserves code (f u)) := by
  constructor
  · intro x y z
    by_cases same : x = y
    · rw [same]
    obtain ⟨k,hk⟩ := e.last same
    obtain ⟨j,⟨_,eq⟩|⟨eq,_⟩⟩ := e.position hk z z
    · omega
    exact eq
  · intro u x y k h
    obtain ⟨j,⟨_,eq⟩|⟨_,g,eq⟩⟩ := e.position h u u
    · omega
    rwa [show k = j by omega]

/-- At exactly one tile per step relative to the right-moving front, all
the control actions are isometries of the binary suffix tree. -/
theorem Exact.control (e : Exact hw code f T s) (hs : (T:Int)-s = w)
    (c : α) : Preserves code (fun a => f a c) := by
  intro a b k h
  obtain ⟨j,⟨g,eq⟩|⟨_,_,eq⟩⟩ := e.position h c c
  · rwa [show k = j by omega]
  omega

theorem Exact.aligned (e : Exact hw code f T s) (ab : a ≠ b)
    (small : ∀ p q r z : α, p ≠ q → r ≠ z → p ≠ r → p ≠ z → q ≠ r → q ≠ z → False) :
    (T:Int)-s = 0 ∨ (T:Int)-s = w := by
  have := e.bounds ab
  by_cases mid : 0 < (T:Int)-s ∧ (T:Int)-s < w
  · obtain ⟨p,q,r,z,pq,rz,pr,pz,qr,qz⟩ := e.fractional ab mid.1 mid.2
    exact False.elim (small p q r z pq rz pr pz qr qz)
  omega

def iterate (g : α → α) : Nat → α → α
  | 0 => id
  | n+1 => fun x => g (iterate g n x)

private theorem iterate_add (g : α → α) (m n : Nat) (x : α) :
    iterate g (m+n) x = iterate g n (iterate g m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g ih

theorem Preserves.iter (g : α → α) (h : Preserves code g) (n : Nat) :
    Preserves code (iterate g n) := by
  intro a b k l
  induction n with
  | zero => exact l
  | succ n ih => exact h ih

theorem Exact.back (e : Exact hw code f T s) {g : α → α} (h : Preserves code g)
    (l : Last code (g a) (g b) i) : Last code a b i := by
  obtain ⟨j,p⟩ := e.last (a := a) (b := b) (fun ab => l.ne (by rw [ab]))
  rwa [l.unique (h p)]

/-- Every action preserving the last differing bit returns to the identity
after 2^w applications, independently of the number of symbols. -/
theorem Exact.power (e : Exact hw code f T s) {g : α → α} (h : Preserves code g)
    (x : α) : iterate g (2^w) x = x := by
  have suffix (n : Nat) (u : α) (k : Fin w) (hk : w ≤ k.val+n) :
      code (iterate g (2^n) u) k = code u k := by
    induction n generalizing u k with
    | zero => omega
    | succ n ih =>
      let G := iterate g (2^n)
      have isom : Preserves code G := h.iter g _
      rw [Nat.pow_succ,Nat.mul_two,iterate_add]
      change code (G (G u)) k = code u k
      by_cases eq : code (G u) k = code u k
      · by_cases same : code (G (G u)) k = code (G u) k
        · exact same.trans eq
        have diff : Last code (G (G u)) (G u) k :=
          ⟨same,fun j hj => ih (G u) j (by omega)⟩
        exact False.elim ((e.back isom diff).1 eq)
      · have diff : Last code (G u) u k := ⟨eq,fun j hj => ih u j (by omega)⟩
        exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _ (isom diff).1 eq
  exact e.inj (funext fun k => suffix w x k (by omega))

/-- Apply a word of right-hand controls, purely as an algebraic operation. -/
def action (f : α → α → α) (word : List α) (x : α) := word.foldl f x

theorem Exact.word_power (e : Exact hw code f T s) (hs : (T:Int)-s = w)
    (word : List α) (x : α) : iterate (action f word) (2^w) x = x := by
  apply e.power
  induction word with
  | nil => exact fun h => h
  | cons c word ih =>
    intro a b k h
    exact ih (e.control hs c h)

private theorem common {x y z : α} (exh : ∀ a : α, a = x ∨ a = y ∨ a = z)
    (xy : Last code x y i) (xz : Last code x z i) (yz : y ≠ z)
    (e : Exact hw code f T s) {g : α → α} (pg : Preserves code g) : g x = x := by
  have same : code y i = code z i :=
    (show ∀ b c d : Bool, b ≠ c → b ≠ d → c = d by decide) _ _ _ xy.1 xz.1
  have forced (a : α) (ne : a ≠ x) : code a i = code y i := by
    rcases exh a with eq|eq|eq
    · exact False.elim (ne eq)
    · rw [eq]
    · rw [eq,same]
  by_cases fixed : g x = x
  · exact fixed
  have must (a : α) (ha : Last code x a i) : g a = x := by
    apply Classical.byContradiction
    intro miss
    exact (pg ha).1 ((forced _ fixed).trans (forced _ miss).symm)
  obtain ⟨k,hk⟩ := e.last yz
  exact False.elim ((pg hk).ne ((must _ xy).trans (must _ xz).symm))

private theorem splitLast (h : Last code a b i) (d : Last code a c j) (gt : j < i) :
    Last code b c i := by
  constructor
  · rw [← d.2 _ gt]
    exact Ne.symm h.1
  · intro k hk
    exact (h.2 _ hk).symm.trans (d.2 _ (by omega))

/-- In a three-symbol alphabet the first suffix split isolates a single
symbol. Every isometry, and hence each controlled permutation, fixes it. -/
theorem ternary_fixed {code : Fin 3 → Fin w → Bool} {f : Fin 3 → Fin 3 → Fin 3}
    (e : Exact hw code f T s) : ∃ a, ∀ g, Preserves code g → g a = a := by
  obtain ⟨i,x⟩ := e.last (a := 0) (b := 1) (by decide)
  obtain ⟨j,y⟩ := e.last (a := 0) (b := 2) (by decide)
  by_cases hi : j < i
  · exact ⟨1,fun _ p => common (by decide) x.symm (splitLast x y hi) (by decide) e p⟩
  by_cases hj : i < j
  · exact ⟨2,fun _ p => common (by decide) y.symm (splitLast y x hj) (by decide) e p⟩
  obtain rfl : i = j := by omega
  exact ⟨0,fun _ p => common (by decide) x y (by decide) e p⟩

theorem ternary {code : Fin 3 → Fin w → Bool} {f : Fin 3 → Fin 3 → Fin 3}
    (e : Exact hw code f T s) :
    ((T:Int)-s = 0 ∧ ∃ x, ∀ a, f a x = x) ∨
    ((T:Int)-s = w ∧ ∃ x, ∀ b, f x b = x) := by
  obtain ⟨x,fixed⟩ := ternary_fixed e
  rcases e.aligned (a := 0) (b := 1) (by decide) (by intros; omega) with eq|eq
  · exact Or.inl ⟨eq,x,fun a => fixed _ ((e.front eq).2 a)⟩
  · exact Or.inr ⟨eq,x,fun b => fixed _ (e.control eq b)⟩

/-- Exactly six Boolean truth tables can pass the geometric test.
Four just move one of the two symbols, possibly complemented.
The two remaining candidates are XOR and its complement. -/
theorem binary {code : Bool → Fin w → Bool} {f : Bool → Bool → Bool}
    (e : Exact hw code f T s) :
    ((T:Int)-s = 0 ∧ ∃ d, ∀ a b, f a b = (b ^^ d)) ∨
    ((T:Int)-s = w ∧ ∃ h : Bool → Bool, ∀ a b, f a b = (a ^^ h b)) := by
  rcases e.aligned (a := false) (b := true) (by decide)
      (by intro p q r z; cases p <;> cases q <;> cases r <;> cases z <;> decide) with eq|eq
  · obtain ⟨left,right⟩ := e.front eq
    obtain ⟨k,hk⟩ := e.last (a := false) (b := true) (by decide)
    have ne := (right false hk).ne
    refine Or.inl ⟨eq,f false false,fun a b => ?_⟩
    rw [left a false b]
    cases b
    · simp
    exact (show ∀ x y : Bool, x ≠ y → y = (true ^^ x) by decide) _ _ ne
  · have sep := (e.speed (a := false) (b := true) (by decide)).mpr eq
    refine Or.inr ⟨eq,f false,fun a b => ?_⟩
    cases a
    · simp
    exact (show ∀ x y : Bool, x ≠ y → y = (true ^^ x) by decide) _ _
      (sep b false true (by decide))

end Rule30.BlockAction
