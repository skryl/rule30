import Rule30.BobbinLanesAgree

/-!
Each first program discrepancy is an exact first spatial
discrepancy. This makes the western coding triangular at the scale
of the stationary returns. The raw bit may depend on all earlier
operations, but always distinguishes the two next operations.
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

def pole (k : Nat) : Int := -↑(extent k)-1

variable {x y : Row} {p q : Program} {n m k : Nat} {i s : Value}

theorem separates (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : Common p q n m k) : x (pole k)=y (pole k) ↔ p (n+k)=q (m+k) := by
  constructor
  · intro e
    have l : pole k<0 := by unfold pole;omega
    rw [a.base _ l,b.base _ l] at e
    have c : Station.Ready (pack (deck p n) 0) p n 0 := HiddenTile.Holly.packed _ _
    have d : Station.Ready (pack (deck q m) 0) q m 0 := HiddenTile.Holly.packed _ _
    have z : bit (pack (deck p n) 0) k=bit (pack (deck q m) 0) k := by
      apply light_cone
      intro j low _
      rw [pack,pack]
      split
      · next u =>
          by_cases t : j=pole k
          · rwa [t]
          exact locked h j (by unfold pole extent period at *;omega) u
      rfl
    rw [operation c,operation d] at z
    simpa using z
  intro e
  have u : Common p q n m (k+1) := by
    intro j l
    by_cases d : j=k
    · rwa [d]
    exact h j (by omega)
  exact start a b u _ (by unfold pole extent;omega) (by unfold pole;omega)

theorem firstDifference (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : Common p q n m k) (d : p (n+k)≠q (m+k)) :
    x (pole k)≠y (pole k) ∧ ∀ j,pole k<j → j<0 → x j=y j := by
  exact ⟨fun e => d ((separates a b h).mp e),fun j l u =>
    start a b h j (by unfold pole at *;omega) u⟩

theorem recover (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : ∀ j<k,x (pole j)=y (pole j)) : Common p q n m k := by
  intro j l
  induction j using Nat.strongRecOn with
  | ind j ih => exact (separates a b (fun r u => ih r u (by omega))).mp (h j l)

theorem complete (a : Station.Ready x p n i) (b : Station.Ready y q m s) :
    Common p q n m k ↔ ∀ j<k,x (pole j)=y (pole j) := by
  refine ⟨?_,recover a b⟩
  intro h j l
  exact start a b h _ (by unfold pole extent;omega) (by unfold pole;omega)

theorem determined (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : ∀ j : Int,j<0 → x j=y j) (r : Nat) : p (n+r)=q (m+r) :=
  recover (k:=r+1) a b (fun _ _ => h _ (by unfold pole;omega)) _ (by omega)

theorem fixedTail (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : Common p q n m k) (f : ∀ j : Int,j< -↑(extent k) → x j=y j)
    (r : Nat) : p (n+r)=q (m+r) := by
  apply determined a b _ r
  intro j l
  by_cases w : j< -↑(extent k)
  · exact f _ w
  exact start a b h _ (by omega) l

theorem exterior (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : Common p q n m k) {u d : Nat} (e : 0<d) (l : u+d≤extent k)
    (v : Exterior x u d) (w : Exterior y u d) (r : Nat) : p (n+r)=q (m+r) := by
  apply fixedTail a b h _ r
  intro j q
  let t := (-j-1-↑u).toNat
  have z : (-1:Int)-↑(u+t)=j := by unfold t;omega
  rw [←z,←v.read e,←w.read e]
  exact start a b h _ (by have := Nat.mod_lt t e;omega) (by omega)

end Rule30.ForwardLoom.Bobbin.Lanes
