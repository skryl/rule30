import Rule30.BobbinLogicReturnWingsRackRear

/-! A nonempty appendant repeats after one full cyclic-tag period.
For a given delay to that appendant, a sufficiently wide row already
has a width-specific terminal word. This bounds the widths covered by
any family of short terminal words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open Action (act below)
open HiddenTile.Ivy.Fifo (table)
set_option Elab.async false

variable {p : CTS.Program} {R : Nat → Nat → Code → Prop}
variable {n m t v k : Nat} {g r : Code}

def dim := port 0 false false ++ [1]

theorem fade (h : Orbit p R) (e : R t (n+3) g) :
    ∃f,R (t+1) (n+2) f ∧ below (g (n+2)) dim=D ++ f (n+1) := by
  obtain ⟨f,q,s⟩ := h _ _ _ e
  rw [Fits] at q
  have d := lastGap false (front:=true) (f:=f) (g:=next g) q.2
  rw [show add (table p t) false=[] from rfl,chain,List.append_nil] at d
  exact ⟨f false,by simpa [width,add] using s false,d⟩

/-- A common future positive appendant suffices. We may cross any
intervening commands on the false branches. -/
theorem futureFree (h : Orbit p R) (lt : n<m) (l : k≤n)
    (e : R t (n+3) g) (d : R v (m+3) r)
    (a : add (table p (t+k)) true≠[]) (b : add (table p (v+k)) true≠[]) :
    ¬ Aligned (g (n+2)) (r (m+2)) := by
  induction k generalizing n m t v g r with
  | zero => exact terminalFree h lt (emits h e a) (emits h d b)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨f,u,w⟩ := fade h e
        obtain ⟨q,z,y⟩ := fade h d
        rw [show t+k.succ=t+1+k by omega] at a
        rw [show v+k.succ=v+1+k by omega] at b
        intro c
        have j := c.run dim
        rw [w,y] at j
        exact ih (n:=n) (m:=m) (by omega) (by omega) u z a b j.strip

theorem finiteCap {α : Type} {B : Nat → α → Prop}
    (f : List α) (h : ∀ a,a ∈ f → ∀ i j,B i a → B j a → i=j) :
    ∃N,∀ a,a ∈ f → ∀ i,B i a → i≤N := by
  induction f with
  | nil => exact ⟨0,by simp⟩
  | cons a f ih =>
    obtain ⟨N,q⟩ := ih (fun b i => h b (List.mem_cons_of_mem _ i))
    by_cases e : ∃i,B i a
    · obtain ⟨i,j⟩ := e
      refine ⟨N+i,?_⟩
      intro b y k s
      rcases List.mem_cons.mp y with rfl|r
      · have := h _ (List.mem_cons_self ..) _ _ j s
        omega
      have := q _ r _ s
      omega
    refine ⟨N,?_⟩
    intro b y k s
    rcases List.mem_cons.mp y with rfl|r
    · exact False.elim (e ⟨k,s⟩)
    exact q _ r _ s

def pool : Nat → List Tape
  | 0 => [[]]
  | n+1 => []::([0,1,2,3,4] : Tape).flatMap (fun i => (pool n).map (List.cons i))

theorem smallWord (n : Nat) (x : Tape) (h : x.length≤n) : x ∈ pool n := by
  induction n generalizing x with
  | zero =>
    have : x=[] := List.length_eq_zero_iff.mp (by omega)
    simp [this,pool]
  | succ n ih =>
    rw [pool]
    cases x with
    | nil => simp
    | cons i x =>
      have s : ∀ i : Digit,i ∈ ([0,1,2,3,4] : Tape) := by decide
      rw [List.length_cons] at h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,s i,
        List.mem_map.mpr ⟨x,ih x (by omega),rfl⟩⟩)

theorem shortCap (h : Orbit p R) (k b : Nat) :
    ∃N,∀ t n g,R t (n+3) g → add (table p (t+k)) true≠[] →
       (g (n+2)).length≤b → n≤N := by
  let B := fun n u => k≤n ∧ ∃ t g,R t (n+3) g ∧ add (table p (t+k)) true≠[] ∧
    g (n+2)=u
  have q : ∀u,u ∈ pool b → ∀n m,B n u → B m u → n=m := by
    rintro u _ n m ⟨s,t,g,e,a,l⟩ ⟨s',v,r,d,b,w⟩
    have z : Aligned (g (n+2)) (r (m+2)) := by rw [l,w];exact .inl (List.prefix_refl _)
    rcases Nat.lt_trichotomy n m with u|u|u
    · exact False.elim (futureFree h u s e d a b z)
    · exact u
    exact False.elim (futureFree h u s' d e b a z.symm)
  obtain ⟨N,d⟩ := finiteCap (B:=B) (pool b) q
  refine ⟨N+k,?_⟩
  intro t n g e a l
  by_cases s : k≤n
  · have := d _ (smallWord _ _ l) n ⟨s,t,g,e,a,rfl⟩
    omega
  omega

theorem comesBack (p : CTS.Program) (t : Nat) :
    table p (t+1+(p.size-1))=table p t := by
  rw [show t+1+(p.size-1)=t+p.size by have := p.positive;omega]
  apply congrArg p.rules
  apply Fin.ext
  exact Nat.add_mod_right _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
