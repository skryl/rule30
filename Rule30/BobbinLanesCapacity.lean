import Rule30.BobbinLanesProfile

/-!
Under a shared far west, one raw bit per turn and one of six
initial classes suffice to determine the complete alarm profile.
The same bound holds for arbitrary ultimately periodic western
backgrounds of known common preperiod and period.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000
open HiddenTile.Birch (Exterior)

def rank (k : Nat) (x : Row) (i : Value) :=
  group i+6*Plan.Packed.pack (fun j => x (pole j)) k

theorem size (k : Nat) (x : Row) (i : Value) : rank k x i<6*2^k := by
  have h := Plan.Packed.pack_lt (fun j => x (pole j)) k
  have u := (groups i i).1
  unfold rank
  omega

variable {x y : Row} {p q : Program} {n m k : Nat} {i s : Value}

theorem agreement (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : rank k x i=rank k y s) : group i=group s ∧ Common p q n m k := by
  have u := (groups i i).1
  have w := (groups s s).1
  unfold rank at h
  have e : Plan.Packed.pack (fun j => x (pole j)) k=
      Plan.Packed.pack (fun j => y (pole j)) k := by omega
  refine ⟨by omega,recover a b ?_⟩
  intro j l
  have f := congrArg (fun v => v.testBit j) e
  simpa [Plan.Packed.pack_bit,l] using f

theorem finitePatch (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : rank k x i=rank k y s) (f : ∀ j : Int,j< -↑(extent k) → x j=y j) :
    Profile x y := by
  obtain ⟨e,l⟩ := agreement a b h
  exact profile a b (fixedTail a b l f) e

theorem sameBudget (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : rank k x i=rank k y s) {u d : Nat} (e : 0<d) (l : u+d≤extent k)
    (v : Exterior x u d) (w : Exterior y u d) : Profile x y := by
  obtain ⟨z,r⟩ := agreement a b h
  exact profile a b (exterior a b r e l v w) z

theorem collision (k : Nat) (x : Nat → Row) (i : Nat → Value) :
    ∃ a b,a<b ∧ b≤6*2^k ∧ rank k (x a) (i a)=rank k (x b) (i b) :=
  Cascade.duplicate _ _ (fun j => size k (x j) (i j))

variable {rows : Nat → Row} {ops : Nat → Program} {pos : Nat → Nat} {starts : Nat → Value}

theorem capacity (k : Nat)
    (g : ∀ j,Station.Ready (rows j) (ops j) (pos j) (starts j))
    (w : ∀ a b,∀ j : Int,j< -↑(extent k) → rows a j=rows b j) :
    ∃ a b,a<b ∧ b≤6*2^k ∧ Profile (rows a) (rows b) := by
  obtain ⟨a,b,l,u,h⟩ := collision k rows starts
  exact ⟨a,b,l,u,finitePatch (g a) (g b) h (w _ _)⟩

theorem periodicCapacity (k : Nat)
    (g : ∀ j,Station.Ready (rows j) (ops j) (pos j) (starts j))
    {u d : Nat} (e : 0<d) (l : u+d≤extent k) (v : ∀ j,Exterior (rows j) u d) :
    ∃ a b,a<b ∧ b≤6*2^k ∧ Profile (rows a) (rows b) := by
  obtain ⟨a,b,l',u',h⟩ := collision k rows starts
  exact ⟨a,b,l',u',sameBudget (g a) (g b) h e l (v _) (v _)⟩

end Rule30.ForwardLoom.Bobbin.Lanes
