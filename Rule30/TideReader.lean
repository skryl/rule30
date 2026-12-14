import Rule30.Tide

/-!
A single literal read over an arbitrarily long blank interval. Two
inputs that differ only at the selected cell have exactly the same
boundary trajectory up through the NOR decision. The continuation
after the selected cell can be prescribed independently.
-/
namespace Rule30.Tide

structure Reader where
  time : Nat
  site : Int
  enabled : Rating.enabled (phase time site)=true
  initial : substrate 0 (site-↑time)=false

namespace Reader

/-- Site minus one puts the physical NOR output at the origin.
Translations by a spatial period admit the same construction. -/
def make (n : Nat) (z : Int) : Reader where
  time := 42*n+24
  site := 21*z-1
  enabled := by
    rw [show phase (42*n+24) (21*z-1)=8 by
      unfold phase
      rw [show 10*(21*z-1)-↑(42*n+24:Nat)=8+42*(5*z-↑n-1) by omega,
        Int.add_mul_emod_self_left]
      rfl]
    decide +kernel
  initial := by
    rw [substrate,show phase 0 (21*z-1-↑(42*n+24:Nat))=2 by
      unfold phase
      rw [show 10*(21*z-1-↑(42*n+24:Nat))-(↑(0:Nat):Int)=
        2+42*(5*z-10*↑n-6) by omega,Int.add_mul_emod_self_left]
      rfl]
    decide +kernel

variable (r : Reader)

def point := r.site-↑r.time
def address := r.site+2+↑r.time

def target : Row := fun i =>
  if i<r.site then substrate r.time i else decide (i=r.site)

theorem first : Cut r.target r.time r.site := by
  constructor
  · intro i e
    simp [target,e]
  simp [target,(selected r.enabled).2.1]

theorem last : r.target r.site=true := by simp [target]

theorem quiet (i : Int) (h : r.site<i) : r.target i=false := by
  simp [target,show ¬i<r.site by omega,show i≠r.site by omega]

def base : Board :=
  Board.prepare r.time r.site r.site r.target (by omega) r.first.before r.last r.quiet

theorem restored : run r.base.x r.time=r.target :=
  (compile r.first.before r.last r.quiet).1

theorem here : r.base.pos r.time=r.site := by
  apply (r.base.cut r.time).unique
  rw [r.restored]
  exact r.first

theorem leftBound : r.base.pos 0≤r.point := by
  apply Int.le_of_not_gt
  intro h
  have z := (r.base.cut 0).before r.point h
  have a : run r.base.x 0 r.point=true := r.base.top
  rw [z] at a
  exact Bool.false_ne_true (r.initial.symm.trans a)

def row (b : Bool) (w : List Bool) : Row := fun i =>
  if i<r.address then r.base.x i else if i=r.address then b
  else (Board.install r.address w).x i

def seed (b : Bool) (w : List Bool) : Board where
  x := r.row b w
  left := r.site-24*↑r.time
  right := r.address+↑w.length+1
  bound := by unfold address; omega
  west i h := by
    rw [row,if_pos (by unfold address;omega)]
    exact r.base.west _ h
  top := by
    rw [row,if_neg (by omega),if_neg (by omega)]
    exact (Board.install r.address w).top
  blank i h := by
    rw [row,if_neg (by omega),if_neg (by omega)]
    exact (Board.install r.address w).blank _ h

variable (b : Bool) (w : List Bool)

theorem selectedBit : (r.seed b w).x r.address=b := by
  simp [seed,row]

theorem rest (k : Fin w.length) :
    (r.seed b w).x (r.address+1+↑k.val)=w[k.val] := by
  change r.row _ _ _=_
  rw [row,if_neg (by omega),if_neg (by omega),Board.data]

theorem differOnly (i : Int) (h : i≠r.address) :
    (r.seed b w).x i=(r.seed (!b) w).x i := by simp [seed,row,h]

theorem hole (i : Int) (l : r.point<i) (u : i<r.address) :
    (r.seed b w).x i=false := by
  change r.row _ _ _=_
  rw [row,if_pos u]
  exact r.base.blank i l

theorem common (u : Nat) (i : Int) (h : i+↑u<r.address) :
    run (r.seed b w).x u i=run r.base.x u i := by
  apply light_cone
  intro j _ hj
  change r.row _ _ _=_
  rw [row,if_pos (by omega)]

private theorem earlier (s : Board) (u v : Nat) :
    s.pos u ≤ s.pos (u+v)+↑v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have := s.speed (u+v)
    rw [← Nat.add_assoc]
    omega

theorem samePath (u : Nat) (l : u≤r.time) : (r.seed b w).pos u=r.base.pos u := by
  have h := earlier r.base u (r.time-u)
  rw [Nat.add_sub_of_le l,r.here] at h
  have a : r.base.pos u+↑u<r.address := by unfold address;omega
  apply ((r.seed b w).cut u).unique
  constructor
  · intro i p
    rw [r.common b w u i (by omega)]
    exact (r.base.cut u).before _ p
  rw [r.common b w u _ a]
  exact (r.base.cut u).different

theorem distance :
    2*↑r.time+2≤r.address-(r.seed b w).pos 0 := by
  rw [r.samePath _ _ _ (by omega)]
  have h := r.leftBound
  unfold point at h
  unfold address
  omega

theorem input :
    run (r.seed b w).x r.time (r.site+2)=b := by
  by_cases h : r.time=0
  · have e : r.site+2=r.address := by unfold address;omega
    rw [e,h,run,r.selectedBit]
  let j := r.site+2-↑r.time
  have a : j+2*↑r.time=r.address := by unfold j address;omega
  have f : ∀ i, j<i → i<j+2*↑r.time → (r.seed b w).x i=false := by
    intro i l u
    apply r.hole _ _ _ _ (by omega)
    unfold point
    unfold j at l
    omega
  have q := HeadBoundary.clear (by omega : 0<r.time) f
  rw [a,r.selectedBit,show j+↑r.time=r.site+2 by unfold j;omega,
    r.hole b w j (by unfold j point;omega) (by omega)] at q
  simpa using q

theorem gate :
    let s := r.seed b w
    s.pos r.time=r.site ∧ s.active r.time=true ∧
    run s.x r.time (r.site+1)=false ∧ run s.x r.time (r.site+2)=b ∧
    run s.x (r.time+1) (r.site+1)=(!b) ∧
    (s.width (r.time+1)<s.width r.time ↔ b=false) ∧
    (s.pos (r.time+1)=r.site+1 ↔ b=true) := by
  let s := r.seed b w
  have p : s.pos r.time=r.site := (r.samePath _ _ _ (by omega)).trans r.here
  have a : s.active r.time=true := by rw [Board.active,p];exact r.enabled
  have u : run s.x r.time (r.site+1)=false := by
    rw [show s=r.seed b w by rfl,r.common _ _ _ _ (by unfold address;omega),r.restored,
      r.quiet _ (by omega)]
  have e : run s.x r.time (r.site+2)=b := r.input _ _
  have h := s.gate r.time a
  unfold Board.result at h
  rw [p,u,e] at h
  refine ⟨p,a,u,e,?_,?_,?_⟩
  · simpa [nor] using h.1
  · exact h.2.1.symm.trans (by rw [h.1];simp [nor])
  exact h.2.2.symm.trans (by rw [h.1];simp [nor])

end Reader
end Rule30.Tide
