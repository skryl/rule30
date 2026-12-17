import Rule30.BobbinStationFoldSource

/-!
A fixed sampling plan for every input and every NAND, independent
of input values. The first crossing supplies inputs and the second
supplies gate results. A third crossing can report only after the
last of these samples.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold.Source
open Array (read store moment)
open Flight (span site)
set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

abbrev Point := Nat × Int

def reads (i : Nat) : Nat → List Point
  | 0 => []
  | z+1 => (read i+272,0)::reads (i+1) z

def writes (i : Nat) : Nat → List Point
  | 0 => [(read i-264,1)]
  | z+1 => (read i,-272)::(read i+824,1)::(read i+1088,6)::writes (i+1) z

def localPlan (g : Bool) (z : Nat) : List Point :=
  if g then (5992,1)::writes 0 z else (8,1)::(552,1)::reads 0 z

def move (m n k : Nat) (r : Point) : Point := (span m k+r.1,site m n k r.2)

def plan (m n k z : Nat) :=
  (localPlan false z).map (move m n k) ++ (localPlan true z).map (move m n (k+1))

def Ordered (s : List Point) := s.Pairwise fun a b => a.1<b.1
def Range (s : List Point) (l u : Nat) := ∀ r∈s, l≤r.1 ∧ r.1<u

private theorem regions (i z : Nat) :
    (Ordered (reads i z) ∧ Range (reads i z) (read i-264) (read (i+z))) ∧
    (Ordered (writes i z) ∧ Range (writes i z) (read i-264) (read (i+z))) := by
  induction z generalizing i with
  | zero =>
    simp [reads,writes,Ordered,Range,Array.read,moment]
    omega
  | succ z ih =>
    obtain ⟨⟨a,f⟩,⟨b,g⟩⟩ := ih (i+1)
    unfold Ordered at a b ⊢
    unfold Range at f g ⊢
    simp only [reads,writes,List.pairwise_cons,List.mem_cons,forall_eq_or_imp,a,b,
      and_true,Array.read,moment] at *
    repeat' apply And.intro
    all_goals first | omega | intro p l; first | have := f p l;omega | have := g p l;omega

private theorem localOrder (g : Bool) (z : Nat) :
    Ordered (localPlan g z) ∧ Range (localPlan g z) 0 (read z) := by
  obtain ⟨⟨a,f⟩,⟨b,h⟩⟩ := regions 0 z
  unfold Ordered at a b ⊢
  unfold Range at f h ⊢
  cases g <;> simp only [localPlan,Bool.false_eq_true,if_true,if_false,List.pairwise_cons,
    List.mem_cons,forall_eq_or_imp,a,b,and_true,Array.read,moment,Nat.zero_add] at *
  all_goals
    repeat' apply And.intro
    all_goals first | omega | intro p l; first | have := f p l;omega | have := h p l;omega

variable (m n k : Nat) (s : List Bool)

private theorem moved (g : Bool) :
    Ordered ((localPlan g s.length).map (move m n k)) ∧
    Range ((localPlan g s.length).map (move m n k)) (span m k) (span m k+store s) := by
  obtain ⟨a,b⟩ := localOrder g s.length
  constructor
  · rw [Ordered,List.pairwise_map]
    exact List.Pairwise.imp (R:=fun a b : Point => a.1<b.1)
      (by intro a b h;exact Nat.add_lt_add_left h _) a
  intro r e
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp e
  have h := b v mem
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left h.2 _⟩

theorem ordered (bound : Array.depth s≤m) :
    Ordered (plan m n k s.length) := by
  obtain ⟨a,b⟩ := moved m n k s false
  obtain ⟨c,d⟩ := moved m n (k+1) s true
  rw [plan,Ordered,List.pairwise_append]
  refine ⟨a,c,?_⟩
  intro x hx y hy
  have l := (b x hx).2
  have r := (d y hy).1
  have h : span m (k+1)=span m k+2^m := Nat.succ_mul _ _
  have e : m<2^m := Nat.lt_two_pow_self
  unfold Array.depth at bound
  omega

theorem earlier (bound : Array.depth s≤m) (lt : k+1<n) {r : Point}
    (mem : r∈plan m n k s.length) :
    r.1<span m n := by
  have h : span m (k+1)=span m k+2^m := Nat.succ_mul _ _
  have e : m<2^m := Nat.lt_two_pow_self
  have f := Nat.mul_le_mul_right (2^m) (show k+1+1≤n by omega)
  rw [Nat.succ_mul] at f
  change span m (k+1)+2^m≤span m n at f
  unfold Array.depth at bound
  rcases List.mem_append.mp mem with a|a
  · have w := ((moved m n k s false).2 r a).2
    omega
  have w := ((moved m n (k+1) s true).2 r a).2
  omega

end Rule30.Quad.Command.BobbinStation.Bank.Fold.Source
