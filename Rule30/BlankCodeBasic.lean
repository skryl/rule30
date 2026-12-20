import Rule30.CenterEdge
import Rule30.Locality

/-!
Width-m aligned binary emulation with a blank tile. The nonzero word
w is read from west to east on [0,m). All other values of w are
irrelevant. Closure is assumed for every concatenation. No local rule
for the resulting tiles is assumed.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

def code (m : Nat) (w x : Row) : Row :=
  fun i => x (i/↑m) && w (i%↑m)

def Used (m : Nat) (w : Row) := ∃ b : Int, 0≤b ∧ b<↑m ∧ w b=true

def Closed (m : Nat) (w : Row) :=
  ∀ x : Row, ∃ y : Row, run (code m w x) m = code m w y

structure First (m : Nat) (w : Row) (b : Int) : Prop where
  lo : 0 ≤ b
  hi : b < ↑m
  on : w b = true
  off : ∀ j, 0 ≤ j → j < b → w j = false

structure Last (m : Nat) (w : Row) (d : Int) : Prop where
  lo : 0 ≤ d
  hi : d < ↑m
  on : w d = true
  off : ∀ j, d < j → j < ↑m → w j = false

theorem Used.first (h : Used m w) : ∃ b, First m w b := by
  induction m with
  | zero => obtain ⟨_,_,_,_⟩ := h;omega
  | succ m ih =>
    by_cases prev : Used m w
    · obtain ⟨b,f⟩ := ih prev
      exact ⟨b,f.lo,Int.lt_trans f.hi (by omega),f.on,f.off⟩
    obtain ⟨b,u,v,e⟩ := h
    have a : b=↑m := by
      apply Classical.byContradiction
      intro k
      exact prev ⟨b,u,by omega,e⟩
    refine ⟨b,u,v,e,fun j hj jh => ?_⟩
    cases r : w j
    · rfl
    · exact False.elim (prev ⟨j,hj,by omega,r⟩)

theorem Used.last (h : Used m w) : ∃ d, Last m w d := by
  let v : Row := fun i => w (↑m-1-i)
  have a : Used m v := by
    obtain ⟨b,u,e,f⟩ := h
    refine ⟨↑m-1-b,by omega,by omega,?_⟩
    unfold v
    rwa [show (m:Int)-1-(↑m-1-b) = b by omega]
  obtain ⟨b,p⟩ := a.first
  have u := p.lo
  have y := p.hi
  refine ⟨↑m-1-b,by omega,by omega,p.on,fun j l r => ?_⟩
  have e := p.off (↑m-1-j) (by omega) (by omega)
  unfold v at e
  rwa [show (m:Int)-1-(↑m-1-j) = j by omega] at e

theorem place (w x : Row) (k : Int) (l : 0≤b) (r : b<↑m) :
    code m w x (k*↑m+b) = (x k && w b) := by
  rw [code,Int.add_comm,Int.add_mul_ediv_right _ _ (by omega),
    Int.add_mul_emod_self, Int.ediv_eq_zero_of_lt l r,Int.zero_add,Int.emod_eq_of_lt l r]

theorem First.edge (f : First m w b) {a : Int} (e : Center.Edge x a) :
    Center.Edge (code m w x) (a*↑m+b) := by
  have u := f.lo
  have v := f.hi
  refine ⟨by rw [place w x a u v,e.1,f.on];rfl,fun j h => ?_⟩
  rw [code]
  by_cases g : j<a*↑m
  · rw [e.2 _ ((Int.ediv_lt_iff_lt_mul (by omega)).mpr g)];rfl
  have q := place w x a (b:=j-a*↑m) (m:=m) (by omega) (by omega)
  rw [show a*↑m+(j-a*↑m)=j by omega, f.off _ (by omega) (by omega)] at q
  exact q.trans (Bool.and_false _)

theorem shifted (w x : Row) (hm : 0<m) (j i : Int) :
    code m w x (i+j*↑m) = code m w (fun a => x (a+j)) i := by
  rw [code, Int.add_mul_ediv_right _ _ (by omega),Int.add_mul_emod_self];rfl

theorem shift_run (w x : Row) (hm : 0<m) (j i : Int) (t : Nat) :
    run (code m w x) t (i+j*↑m) = run (code m w (fun a => x (a+j))) t i := by
  induction t generalizing i with
  | zero => exact shifted w x hm j i
  | succ t ih =>
    rw [run,run,step,step,show i+j*↑m-1=i-1+j*↑m by omega,
      show i+j*↑m+1=i+1+j*↑m by omega,ih,ih,ih]

end Rule30.BlankCode
