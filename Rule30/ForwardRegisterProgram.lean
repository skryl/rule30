import Rule30.ForwardRegisterSweep

/-!
Set any finite list of port instructions and pairs independently,
including both targets at each write. Program the staggered samples
in causal order. All inversion belongs to compilation. Truncating
once at the end yields a finite initial patch with blank tails.
-/
namespace Rule30.ForwardRegister
open RingScan
open ForwardWall (Through)
open Arithmetic (Agree)

def Port.raw (p : Port) : Tape
  | 1 => p.aux
  | 2 => p.before.left ^^ p.before.right
  | 3 => (p.before.left ^^ p.before.right) ^^ p.side
  | 4 => p.before.left
  | _ => false

def insert (y : Tape) (a : Nat) (p : Port) : Tape :=
  fun j => if j≤a then y j else p.raw (j-a)

def setPort (y : Tape) (u r : Nat) (p : Port) :=
  passes (insert (steps y (2*r)) (u+4*r) p) (2*r)

def assign (y : Tape) (u : Nat) (p : Nat → Port) : Nat → Tape
  | 0 => y
  | r+1 => setPort (assign y u p r) u r (p r)

def trim (y : Tape) (n : Nat) : Tape := fun i => if i<n then y i else false

variable {y z : Tape} {u r n : Nat}

theorem installed (y : Tape) (u r : Nat) (p : Port) :
    Through (setPort y u r p) y (u+4*r) ∧ port (setPort y u r p) u r=p := by
  constructor
  · apply ForwardReach.backward (t:=2*r)
    rw [setPort,cancel]
    exact fun _ e => if_pos e
  rw [port,setPort,cancel]
  generalize steps y (2*r)=x
  generalize u+4*r=a
  have l (i : Nat) (h : 0<i) : insert x a p (a+i)=p.raw i := by
    rw [insert,if_neg (by omega),Nat.add_sub_cancel_left]
  simp only [l 1 (by decide),l 2 (by decide),l 3 (by decide),l 4 (by decide),Port.raw]
  simp only [show ∀ u v : Bool, (u ^^ (u ^^ v))=v by decide]

theorem port_copy (e : Through y z n) (l : u+4*r+4≤n) : port y u r=port z u r := by
  have c (i : Nat) (a : i≤4) :
      steps y (2*r) (u+4*r+i)=steps z (2*r) (u+4*r+i) :=
    e.time _ _ (by omega)
  simp only [port,c 1 (by decide),c 2 (by decide),c 3 (by decide),c 4 (by decide)]

theorem assigned (y : Tape) (u : Nat) (p : Nat → Port) (n : Nat) :
    Through (assign y u p n) y u ∧ ∀ r<n, port (assign y u p n) u r=p r := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,by intro r e;omega⟩
  | succ n ih =>
    rw [assign]
    obtain ⟨a,d⟩ := installed (assign y u p n) u n (p n)
    refine ⟨fun j hj => (a j (by omega)).trans (ih.1 j hj),?_⟩
    intro r hr
    by_cases e : r=n
    · rw [e,d]
    rw [port_copy a (by omega),ih.2 _ (by omega)]

namespace Board

def seed (b : Board) (g : Nat) (v : Tape) (x : Bool) (p : Nat → Port) (n : Nat) :=
  let w := b.write g (b.code g v (fun _ => x))
  trim (passes (assign w b.u p n) (b.P-g)) (b.u+b.W)

theorem blank (b : Board) (g : Nat) (v : Tape) (x : Bool) (p : Nat → Port) (n j : Nat)
    (l : b.u+b.W≤j) : b.seed g v x p n j=false := if_neg (by omega)

end Board

namespace Clock
variable {b : Board} {g : Nat}

theorem programmed (h : Clock b g) (v : Tape) (x : Bool) (p : Nat → Port) (l : 4*n<b.W) :
    let y := b.seed g v x p n
    let w := b.write g y
    b.Loaded g y (b.phase v) ∧ Agree b.n (b.low y) v ∧ y b.u=x ∧
    w b.u=(x ^^ b.test b.n v) ∧ ∀ r<n, port w b.u r=p r := by
  let c := b.code g v (fun _ => x)
  let z := assign (b.write g c) b.u p n
  let y := b.seed g v x p n
  have t : Through y (passes z (b.P-g)) (b.u+b.W-1) := by
    intro i e
    exact if_pos (show i<b.u+b.W by omega)
  have a : Through (b.write g y) z (b.u+b.W-1) := by
    have w := t.time (b.P-g)
    rwa [cancel] at w
  have r := assigned (b.write g c) b.u p n
  have d : Through y c b.u := by
    apply ForwardReach.backward (t:=b.P-g)
    exact fun j hj => (a j (by omega)).trans (r.1 _ hj)
  have f : c b.u=x := congrFun (b.code_high g v (fun _ => x)) 0
  have o : b.Loaded g y (b.phase v) :=
    fun j hj => (d _ (by omega)).trans (h.valid.code g v (fun _ => x) j hj)
  have m : Agree b.n (b.low y) v :=
    fun j hj => (h.values o j hj).trans ((h.valid.select _).2 j hj)
  refine ⟨o,m,(d _ (Nat.le_refl _)).trans f,?_,?_⟩
  · exact (a _ (by omega)).trans ((r.1 _ (Nat.le_refl _)).trans (h.apply v (fun _ => x)))
  intro j hj
  exact (port_copy a (r:=j) (u:=b.u) (by omega)).trans (r.2 _ hj)

end Clock
end Rule30.ForwardRegister
