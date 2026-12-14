import Rule30.ForwardWallWindow

/-!
Generation of a new active pair from any nonempty finite initial row.
The large period of the old prefix leaves a long gap of zeros. Farther
out there must be a one, since the last one advances by two rays per tick.
The first equal pair after that one supplies the changing boundary.
-/
namespace Rule30.ForwardWall
open RingScan

structure Edge (x : Tape) (r : Nat) : Prop where
  bit : x r=true
  after : ∀ j>r,x j=false

structure Isolated (x : Tape) (d : Nat) : Prop where
  room : 162≤d
  bit : x d=true
  clear : ∀ i, d≤i+160 → i<d → x i=false

def Turns (x : Tape) (i : Nat) := ∀ t<80,steps x (t+1) i=(!steps x t i)

variable {x : Tape} {r d j i k : Nat}

theorem Edge.one (e : Edge x r) : Edge (push x) (r+2) := by
  constructor
  · rw [push,e.after _ (by omega),e.bit]
    simp
  intro j h
  match j with
  | 0 | 1 => omega
  | i+2 =>
    rw [push,e.after _ (by omega),e.after _ (by omega),e.after _ (by omega)]
    rfl

theorem Edge.march (e : Edge x r) (t : Nat) : Edge (steps x t) (r+2*t) := by
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [show r+2*(t+1)=r+2*t+2 by omega]
    exact ih.one

theorem Isolated.stripe (h : Isolated x d) (t i : Nat)
    (a : d+2*t≤i+160) (b : i<d) : steps x t i=false := by
  have := h.room
  induction t generalizing i with
  | zero => exact h.clear i (by omega) b
  | succ t ih =>
    match i with
    | 0 | 1 => omega
    | j+2 =>
      rw [steps,push,ih (j+2) (by omega) b,ih (j+1) (by omega) (by omega),
        ih j (by omega) (by omega)]
      rfl

theorem Isolated.still (h : Isolated x d) (t : Nat) (a : t≤80) : steps x t d=true := by
  have := h.room
  induction t with
  | zero => exact h.bit
  | succ t ih =>
    match d with
    | 0 | 1 => omega
    | j+2 =>
      rw [steps,push,ih (by omega),h.stripe t (j+1) (by omega) (by omega),
        h.stripe t j (by omega) (by omega)]
      rfl

theorem Turns.same (a : Turns x i) (b : Turns x k) (t : Nat) (h : t≤80) :
    steps x t i=steps x t k ↔ x i=x k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [a t (by omega),b t (by omega)]
    simpa using ih (by omega)

theorem Isolated.turns (h : Isolated x d) (alt : ∀ i, d<i → i<j → x i≠x (i+1))
    (a : d<k) (b : k≤j+1) : Turns x k := by
  have := h.room
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t ht
    match k with
    | 0 | 1 => omega
    | i+2 =>
      rw [steps,push]
      have z : (steps x t (i+1) || steps x t i)=true := by
        by_cases h₁ : i+1=d
        · rw [h₁,h.still _ (by omega)];rfl
        by_cases h₂ : i=d
        · rw [h₂,h.still _ (by omega)];simp
        have u := ih i (by omega) (by omega) (by omega)
        have v := ih (i+1) (by omega) (by omega) (by omega)
        have ne := mt (u.same v t (by omega)).mp (alt i (by omega) (by omega))
        cases p : steps x t i <;> cases q : steps x t (i+1) <;> simp_all
      rw [z]
      simp

theorem Isolated.wall (h : Isolated x d) (a : d<j) (eq : x j=x (j+1))
    (alt : ∀ i, d<i → i<j → x i≠x (i+1)) : Drive x j 80 := by
  have u : Turns x j := h.turns alt a (by omega)
  have v : Turns x (j+1) := h.turns alt (by omega) (by omega)
  exact fun t lt => ⟨(u.same v t (by omega)).mpr eq,v t lt⟩

/-- First hit among the next n+1 cells, with the last cell as fallback. -/
def seek (f : Tape) (lo : Nat) : Nat → Nat
  | 0 => lo
  | n+1 => if f lo then lo else seek f (lo+1) n

theorem found (f : Tape) (lo n : Nat) (endHit : f (lo+n)=true) :
    let p := seek f lo n
    lo≤p ∧ p≤lo+n ∧ f p=true ∧ ∀ i,lo≤i → i<p → f i=false := by
  induction n generalizing lo with
  | zero =>
    dsimp only [seek]
    exact ⟨by omega,by omega,endHit,by intro i a b; omega⟩
  | succ n ih =>
    dsimp only [seek]
    split
    · rename_i e
      exact ⟨by omega,by omega,e,by intro i a b;omega⟩
    rename_i e
    obtain ⟨a,b,c,d⟩ := ih (lo+1) (by rw [show lo+1+n=lo+(n+1) by omega];exact endHit)
    refine ⟨by omega,by omega,c,?_⟩
    intro i u v
    by_cases g : i=lo
    · rw [g];simp_all
    exact d i (by omega) v

def jump (r : Nat) := 2^(r+200)

def size (r : Nat) := r+2*jump r

theorem large (r : Nat) : r+200<jump r := Nat.lt_two_pow_self

theorem bigger (r : Nat) : r+200<size r := by
  have := large r
  unfold size
  omega

def source (x : Tape) (r : Nat) := seek x (r+200) (size r-(r+200))

def equalPair (x : Tape) (i : Nat) := x i == x (i+1)

def boundary (x : Tape) (r : Nat) :=
  let d := source x r
  seek (equalPair x) (d+1) (size r+1-(d+1))

theorem stable (x : Tape) (r : Nat) (a : i<r+200) :
    steps x (jump r) i=x i := by
  have z := cyclic x 0 (r+200) i a
  rw [Nat.zero_add,steps] at z
  exact z

theorem Edge.front (e : Edge x r) :
    let y := steps x (jump r)
    r+200≤source y r ∧ source y r≤size r ∧ Isolated y (source y r) := by
  let y := steps x (jump r)
  have h : Edge y (size r) := e.march (jump r)
  have := bigger r
  obtain ⟨a,b,c,g⟩ := found y (r+200) (size r-(r+200))
    (by rw [show r+200+(size r-(r+200))=size r by omega];exact h.bit)
  change r+200≤source y r ∧ source y r≤size r ∧ Isolated y (source y r)
  unfold source
  refine ⟨a,by omega,⟨by omega,c,?_⟩⟩
  intro i u v
  by_cases l : r+200≤i
  · exact g i l v
  have eq : y i=x i := stable x r (by omega)
  exact eq.trans (e.after _ (by omega))

theorem Edge.generated (e : Edge x r) :
    let y := steps x (jump r)
    let j := boundary y r
    r+200<j ∧ j≤size r+1 ∧ Block y (locate y j) := by
  let y := steps x (jump r)
  let d := source y r
  have h : Edge y (size r) := e.march (jump r)
  obtain ⟨a,b,c⟩ := e.front
  change r+200≤d at a
  change d≤size r at b
  have last : equalPair y (size r+1)=true := by
    rw [equalPair,h.after _ (by omega),h.after _ (by omega)];rfl
  obtain ⟨s,t,u,v⟩ := found (equalPair y) (d+1) (size r+1-(d+1))
    (by rw [show d+1+(size r+1-(d+1))=size r+1 by omega];exact last)
  let j := boundary y r
  change d+1≤j at s
  change j≤d+1+(size r+1-(d+1)) at t
  change equalPair y j=true at u
  change r+200<j ∧ j≤size r+1 ∧ Block y (locate y j)
  refine ⟨by omega,by omega,located (c.wall s (by simpa [equalPair] using u) ?_)⟩
  intro i h₁ h₂
  simpa [equalPair] using v i h₁ h₂

end Rule30.ForwardWall
