import Rule30.DualCycle

/-!
Seven pairs of instruction words differ in exactly one raw cell.
A bit supplied there can replace either register, shift either way,
choose between NAND and preservation of the first register, drive
a full adder or supply a Rule 30 cell.
-/
namespace Rule30.Twin.Dual
open RingScan

inductive Mode where
  | first | second | right | left | guard | add | cell
  deriving DecidableEq, Repr

def Mode.slot : Mode → Nat
  | .first => 17
  | .second | .right => 23
  | .left => 20
  | .guard => 11
  | .add => 20
  | .cell => 13

def Mode.op (m : Mode) (x : Bool) (s : Pair) : Pair :=
  match m with
  | .first => ⟨x,s.b⟩
  | .second => ⟨s.a,x⟩
  | .right => ⟨s.b,x⟩
  | .left => ⟨x,s.a⟩
  | .guard => ⟨if x then s.a else !(s.a && s.b),s.b⟩
  | .add => ⟨!(s.a ^^ s.b ^^ x),(s.a && x) || (s.a && s.b) || (x && s.b)⟩
  | .cell => ⟨s.b ^^ (s.a || !x),s.a⟩

theorem Mode.fits (m : Mode) : m.slot<30 := by cases m <;> decide

theorem Mode.raw (m : Mode) (b : Bool) : word (compile (m.op b)) m.slot=b := by
  cases m <;> cases b <;> decide

theorem Mode.switch (m : Mode) (b : Bool) :
    ∀ i : Fin 30, word (compile (m.op b)) i.val=
      if i.val=m.slot then b else word (compile (m.op false)) i.val := by
  cases m <;> cases b <;> decide +kernel

theorem Mode.other (m : Mode) (a b : Bool) (i : Nat) (h : i≠m.slot) (e : i<30) :
    word (compile (m.op a)) i=word (compile (m.op b)) i := by
  rw [m.switch a ⟨i,e⟩,m.switch b ⟨i,e⟩,if_neg h,if_neg h]

theorem Mode.attached (m : Mode) (a b : Bool) (x : Tape) (i : Nat) (h : i≠m.slot) :
    attach (compile (m.op a)) x i=attach (compile (m.op b)) x i := by
  rw [attach,attach,put,put]
  split
  · exact m.other _ _ _ h (by assumption)
  rfl

def Mode.site (m : Mode) (k : Nat) := address k+40+m.slot

def Mode.load (m : Mode) (p : Program) (k : Nat) (a : Bool) : Program :=
  fun j => if j=k then m.op a else p j

theorem Mode.loaded (m : Mode) (p : Program) (k : Nat) (a : Bool) : m.load p k a k=m.op a :=
  if_pos rfl

variable (m : Mode) (p : Program) (k : Nat) (a b : Bool)

theorem Mode.loaded_stream (i : Nat) (h : i<70*k+m.slot ∨ 82*k+m.slot<i) :
    stream (m.load p k a) i=stream (m.load p k b) i := by
  induction k generalizing p i with
  | zero =>
    have e (c : Bool) : tail (m.load p 0 c)=tail p := by
      funext j
      rw [tail,tail,load,if_neg (by omega)]
    rw [expansion (m.load p 0 a),expansion (m.load p 0 b),e,e,m.loaded,m.loaded]
    exact m.attached _ _ _ _ (by omega)
  | succ k ih =>
    have e (c : Bool) : tail (m.load p (k+1) c)=m.load (tail p) k c := by
      funext j
      simp only [tail,load,Nat.succ.injEq]
    by_cases z : i<70
    · rw [expansion (m.load p (k+1) a),expansion (m.load p (k+1) b)]
      have f (c : Bool) : m.load p (k+1) c 0=p 0 := if_neg (by omega)
      rw [f,f]
      exact prefix_attach _ (n:=0) (fun _ r => by omega) z
    rw [show i=i-70+70 by omega,rest,rest,e,e]
    exact include_local (fun j _ _ => ih (tail p) j (by omega))

theorem Mode.loaded_patch (s : Pair) (i : Nat) (h : i<m.site k ∨ m.site k+12*k<i) :
    input (m.load p k a) s i=input (m.load p k b) s i := by
  rw [input,input,put,put]
  split
  · rfl
  exact m.loaded_stream _ _ _ _ _ (by unfold site address at h;omega)

theorem Mode.present (s : Pair) (h : Nat) :
    view (m.load p k a) s h k (m.site k)=a := by
  rw [site,instruction _ _ _ _ _ m.fits,m.loaded,m.raw]

theorem Mode.one (s : Pair) (h i : Nat) (u : i<width h (6*k)) :
    view (m.load p k b) s h k i=
      replace (view (m.load p k a) s h k) (m.site k) b i := by
  by_cases z : i<m.site k
  · rw [replace,if_neg (by omega),view,view,run_eq,run_eq]
    exact local_steps _ _ (fun _ _ _ => m.loaded_patch _ _ _ _ _ _ (.inl (by omega)))
  by_cases y : i=m.site k
  · subst i;rw [replace,if_pos rfl,m.present]
  rw [replace,if_neg y,seen _ _ _ _ _ u,seen _ _ _ _ _ u]
  have d : i≥address k+40 := by unfold site at z;omega
  have e (c : Bool) : shift (m.load p k c) (k+1)=shift p (k+1) := by
    funext j
    rw [shift,load,if_neg (by omega),shift]
  let j := i-(address k+40)
  have r (c : Bool) : stage (m.load p k c) s k i=
      attach (compile (m.op c)) (stream (shift p (k+1))) j := by
    have w := congrFun (running (m.load p k c) s k).rest j
    rw [Loop.drop,e,m.loaded,show address k+40+j=i by unfold j;omega] at w
    exact w
  rw [r,r]
  exact m.attached _ _ _ j (by unfold site at y;unfold j;omega)

end Rule30.Twin.Dual
