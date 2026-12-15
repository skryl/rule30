import Rule30.DoubleLiveRouteTripleWrite
import Rule30.DoubleLiveRouteMirrorClock

/-!
At a label each simultaneous pair of positivity tests can select an
arbitrary instruction, including a halt. Four three-input AND cells
form each output bit. The four program bits are installed without
operands. Each operand drives only its own gate input.
-/
namespace Rule30.Two.Grid.Triple
open Ray (Label Table State)
open Double.Live

abbrev Program (m : Nat) := Bool → Bool → Table m

variable {m h t x y k j : Nat} {p : Program m} {q : Label m} {s : State m}
  {z : Row} {a : Train}

def freeze (p : Program m) (s : State m) := p (decide (0<s.x)) (decide (0<s.y))
def next (p : Program m) (s : State m) := Two.step (freeze p s) s
def done (p : Program m) (s : State m) := stopped (freeze p s) s

def ordinary (p : Table m) : Program m := fun _ _ => p

theorem specialization (p : Table m) :
    next (ordinary p)=Two.step p ∧ done (ordinary p)=stopped p := ⟨rfl,rfl⟩

def slot (j d : Nat) := 4*(j+1)+d
def length (m : Nat) := 4*(span m+1)

def bitAt (p : Program m) (q : Label m) (u v : Bool) (j : Nat) :=
  program q (p u v q) j && operands m u v j

def candidate (p : Program m) (q : Label m) (u v : Bool) (j d : Nat) : Lane :=
  let l := decide (d%2=1)
  let r := decide (d/2=1)
  ⟨bitAt p q l r j,u == l,v == r⟩

/-- The program pin ignores both operands. Each other pin ignores
the program, the label and the opposite operand. -/
theorem separate (p w : Program m) (q q' : Label m) (u v u' v' : Bool) (j d : Nat) :
    (candidate p q u v j d).permit=(candidate p q u' v' j d).permit ∧
    (candidate p q u v j d).left=(candidate w q' u v' j d).left ∧
    (candidate p q u v j d).right=(candidate w q' u' v j d).right := ⟨rfl,rfl,rfl⟩

def field (a : Train) (j : Nat) :=
  a (slot j 0) || a (slot j 1) || a (slot j 2) || a (slot j 3)

def label (m : Nat) (a : Train) := number (fun i => field a (4+i)) (bits m)
def route (m : Nat) (a : Train) :=
  select (fun d => number (fun i => field a (lane m d i)) (bits m))

def Packet (p : Program m) (q : Label m) (u v : Bool) (a : Train) :=
  ∀ j<span m, ∀ d<4, a (slot j d)=(candidate p q u v j d).out

variable {u v : Bool}

theorem Packet.field (g : Packet p q u v a) (l : j<span m) :
    Triple.field a j=bitAt p q u v j := by
  rw [Triple.field,g _ l _ (by decide),g _ l _ (by decide),g _ l _ (by decide),
    g _ l _ (by decide)]
  cases u <;> cases v <;> simp [candidate,Lane.out]

theorem Packet.label (g : Packet p q u v a) : Triple.label m a=q.val := by
  apply number_eq (fits (by omega))
  intro i h
  rw [g.field (by unfold span;omega)]
  simp [bitAt,program,operands,show ¬4+i<2 by omega,show 4+i≠2 by omega,
    show 4+i≠3 by omega,show 4+i≠1 by omega,show 4+i-4=i by omega,
    show 4+i<4+bits m by omega]

theorem Packet.wire (g : Packet p q u v a) {d i : Nat} (h : d<6) (l : i<bits m) :
    Triple.field a (lane m d i)=bit (vote (p u v q) u v d) i := by
  have b : 4+bits m≤lane m d i := by unfold lane;omega
  have e : lane m d i-(4+bits m)=bits m*d+i := by unfold lane;omega
  rw [g.field (lane_small h l)]
  simp only [bitAt,program,operands,if_neg (show ¬lane m d i<2 by omega),
    if_neg (show lane m d i≠0 by omega),if_neg (show lane m d i≠1 by omega),
    if_neg (show lane m d i≠2 by omega),if_neg (show lane m d i≠3 by omega),
    if_neg (Nat.not_lt.mpr b),e,Nat.mul_add_div (bit_pos m),Nat.div_eq_of_lt l,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt l,vote]
  cases rail u v d <;> simp [bit_zero]

theorem Packet.route (g : Packet p q u v a) : Triple.route m a=edge (p u v q) u v :=
  select_eq _ _ _ (fun _ h => number_eq (vote_fit _ _ _ _) (fun _ l => g.wire h l))

theorem Packet.report (g : Packet p q u v a) :
    Triple.field a 0=u ∧ Triple.field a 1=v ∧
    (Triple.field a 2=true ↔ p u v q=.halt) := by
  rw [g.field (by unfold span;omega),g.field (by unfold span;omega),
    g.field (by unfold span;omega)]
  cases e : p u v q <;>
    simp [bitAt,e,program,operands,Ray.done,show 2<4+bits m by omega]

end Rule30.Two.Grid.Triple
