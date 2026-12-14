import Rule30.Crossing.Board

/-!
Simultaneous diagnostic of every second write. Editing any selection
of data cells on tick five yields the specified changes at later
gates. The edited row then evolves autonomously, with the same
readouts at every common return of the banks.
-/
namespace Rule30.PhaseReader.Memory.Route.Cycle
open MovingCounter Packet Plan.Packed Routing Strip
open Connect (local_eq turn_eq)

def touch (n : Nat) (x : Row) (b e : Data) :=
  atSite (patch b e (atSite x (-address n)) (n+1)) (address n)

def changed (n : Nat) (u v b e : Data) :=
  touch n (front (board n u v) 5) b e

variable {n i : Nat} {x : Row} {b e : Data}

theorem touch_inputs (le : i ≤ n) :
    touch n x b e (position n i) = b i ∧ touch n x b e (position n i+4) = e i := by
  rw [touch,atSite,atSite,
    show address n+position n i=address i by unfold position;omega,
    show address n+(position n i+4)=address i+4 by unfold position;omega]
  exact written_at (by omega) _ _ _

theorem touch_only (j : Int)
    (free : ∀ i : Nat, i ≤ n → j ≠ position n i ∧ j ≠ position n i+4) :
    touch n x b e j = x j := by
  rw [touch,atSite,untouched,atSite]
  · congr 1;omega
  intro i lt
  have p := free i (by omega)
  unfold position at p
  omega

theorem step_five (le : i ≤ n) (u v : Data) :
    front (board n u v) 5 (position n i) = (u i ^^ v i) ∧
    front (board n u v) 5 (position n i+4) = v i := by
  have p := (local_window le u v).cells.2.2
  rw [local_eq,atSite,atSite,Int.add_zero] at p
  exact p

private theorem near (le : i ≤ n) (j : Int)
    (lo : -52*(↑(slot i)+1) ≤ j) (hi : j ≤ 12+20*slot i) :
    atSite (touch n x b e) (position n i) j =
      change (atSite x (position n i)) (b i) (e i) j := by
  obtain ⟨p,q⟩ := touch_inputs (x:=x) (b:=b) (e:=e) le
  rw [atSite,change]
  split
  · subst j;rw [Int.add_zero,p]
  split
  · subst j;exact q
  rw [atSite]
  apply touch_only
  intro k _
  unfold position address
  by_cases eq : k=i
  · subst k;omega
  rcases Nat.lt_or_gt_of_ne eq with lt|gt
  · have := far lt;omega
  · have := far gt;omega

/-- All edits occur on one row. Each result depends on the two raw
data cells and, for the high output, its own second low write. -/
theorem parallel (le : i ≤ n) (u v b e : Data) (k : Nat) (cap : 3*k ≤ slot i) :
    let y := changed n u v b e
    let t := 27+108*k
    let j := position n i - 46 - 156*(k:Int)
    front y t j = (!(u i) && v i) ∧ front y t (j+4) = (u i && !(v i) && b i) := by
  intro y t j
  let z := atSite (board n u v) (position n i)
  let w := change (front z 5) (b i) (e i)
  have q := (local_window le u v).again (b i) (e i) k (by omega)
  change run w t (-19-48*(k:Int)) = _ ∧ run w t (-19-48*(k:Int)+4) = _ at q
  have eq (l : Int) (lo : -19-48*(k:Int) ≤ l) (hi : l ≤ -19-48*(k:Int)+4) :
      run (atSite y (position n i)) t l = run w t l := by
    apply light_cone
    intro a low high
    unfold w z
    rw [local_eq]
    exact near le a (by unfold t at *;omega) (by unfold t at *;omega)
  rw [← eq _ (by omega) (by omega),← eq (_+4) (by omega) (by omega),
    shift,shift] at q
  rw [front,front,
    show j+↑t=position n i+(-19-48*(k:Int)) by unfold j t;omega,
    show j+4+↑t=position n i+(-19-48*(k:Int)+4) by unfold j t;omega]
  exact q

private theorem edited_blank (n : Nat) (u v b e : Data) (j : Int)
    (hi : 12-address n < j) : changed n u v b e j = false := by
  rw [changed,touch_only]
  · have p := Cascade.ahead (board n u v) (12-address n) (blank n u v) 5
      (12-address n-j) (by omega)
    rw [Cascade.frame,show 12-address n+(↑(5:Nat):Int)-(12-address n-j)=j+↑(5:Nat)
      by omega] at p
    exact p
  intro i _
  unfold position
  have z : address i ≤ 0 := by unfold address;omega
  omega

/-- One edit, then no further intervention. On every common return
all stores show their altered values and their corresponding gates
show the predicted results. -/
theorem persistent (le : i ≤ n) (u v b e : Data) (k m : Nat) (cap : 3*k ≤ slot i) :
    let y := changed n u v b e
    let t := period (slot n)*m
    let j := position n i - 46 - 156*(k:Int)
    front y t (position n i) = b i ∧ front y t (position n i+4) = e i ∧
    front y (27+108*k+t) j = (!(u i) && v i) ∧
    front y (27+108*k+t) (j+4) = (u i && !(v i) && b i) := by
  intro y t j
  have a := earlier le
  have h (l : Int) (lo : j ≤ l) (d : Nat) : front y (d+t) l = front y d l := by
    apply dyadic y (12-address n) (edited_blank n u v b e) (radius (slot n)) d t
      (Nat.dvd_mul_right ..) l
    unfold radius
    unfold j position address at *
    omega
  have atZero (l : Int) (lo : j ≤ l) : front y t l = y l := by
    simpa [front,run] using h l lo 0
  rw [atZero _ (by unfold j;omega),atZero _ (by unfold j;omega),
    h j (by omega),h (j+4) (by omega)]
  obtain ⟨p,q⟩ := touch_inputs (x:=front (board n u v) 5) (b:=b) (e:=e) le
  exact ⟨p,q,parallel le u v b e k cap⟩

end Rule30.PhaseReader.Memory.Route.Cycle
