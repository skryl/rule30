import Rule30.Crossing.Addresses

/-!
A bank array made by changing only individual data cells on one
row of the growing controller. After rebasing, the left tail has
the same period and phase for all sizes. Each bank runs independently
through its certified capacity, including two-bit reads and the
return of the entire window needed by a subsequent write.
-/
namespace Rule30.PhaseReader.Memory.Route.Cycle
open MovingCounter Packet Plan.Packed Routing Strip
open Connect (local_eq turn_eq)

abbrev Data := Nat → Bool

def patch (u v : Data) (x : Row) : Nat → Row
  | 0 => x
  | m+1 => fun i =>
    if i = address m then u m else if i = address m + 4 then v m
    else patch u v x m i

def position (n i : Nat) := address i - address n
def board (n : Nat) (u v : Data) :=
  atSite (patch u v (front clock (sweep n)) (n+1)) (address n)

variable {i n m : Nat} {x : Row} {u v : Data}

theorem untouched (j : Int) (h : ∀ i : Nat, i < m → j ≠ address i ∧ j ≠ address i+4) :
    patch u v x m j = x j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨p,q⟩ := h m (by omega)
    rw [patch];dsimp only;rw [if_neg p,if_neg q]
    exact ih (fun i hi => h i (by omega))

theorem written_at (lt : i < m) (u v : Data) (x : Row) :
    patch u v x m (address i) = u i ∧ patch u v x m (address i+4) = v i := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases eq : m=i
    · subst m
      rw [patch];dsimp only;rw [if_pos rfl,if_neg (by omega),if_pos rfl]
      exact ⟨rfl,rfl⟩
    obtain ⟨a,b⟩ := separate eq (address i) (by omega) (by omega)
    obtain ⟨c,d⟩ := separate eq (address i+4) (by omega) (by omega)
    rw [patch];dsimp only;rw [if_neg a,if_neg b,if_neg c,if_neg d]
    exact ih (by omega)

theorem linked (le : i ≤ n) (u v : Data) :
    Window (atSite (patch u v (front clock (sweep n)) (n+1)) (address i))
      (slot i+1) (u i) (v i) := by
  apply ((simultaneous n i le).rewrite (u i) (v i)).same
  intro j lo hi
  obtain ⟨a,b⟩ := written_at (i:=i) (m:=n+1) (by omega) u v (front clock (sweep n))
  rw [atSite,change]
  split
  · subst j;rw [Int.add_zero,a]
  split
  · subst j;exact b
  rw [atSite]
  apply untouched
  intro k _
  by_cases hk : k=i
  · subst k;omega
  exact separate hk _ (by omega) (by omega)

theorem local_window (le : i ≤ n) (u v : Data) :
    Window (atSite (board n u v) (position n i)) (slot i+1) (u i) (v i) := by
  have eq : atSite (board n u v) (position n i) =
      atSite (patch u v (front clock (sweep n)) (n+1)) (address i) := by
    funext j
    rw [board,position,atSite,atSite,atSite]
    congr 1;omega
  rw [eq]
  exact linked le u v

theorem inputs (n : Nat) (u v : Data) :
    (∀ i : Nat, i ≤ n →
      board n u v (position n i) = u i ∧ board n u v (position n i+4) = v i) ∧
    (∀ j : Int, (∀ i : Nat, i ≤ n → j ≠ position n i ∧ j ≠ position n i+4) →
      board n u v j = stride clock (slot n) j) := by
  constructor
  · intro i le
    have p := (local_window le u v).cells
    exact ⟨by simpa [atSite] using p.1,p.2.1⟩
  intro j h
  rw [board,atSite,stride,atSite]
  apply untouched
  intro i lt
  have p := h i (by omega)
  unfold position at p
  omega

theorem left (n : Nat) (u v : Data) :
    Recorded (board n u v) (u n) (v n) := by
  have p := local_window (i:=n) (Nat.le_refl n) u v
  have e : atSite (board n u v) (position n n) = board n u v := by
    funext i;simp [position,atSite]
  rw [e] at p
  refine ⟨?_,p.2⟩
  intro j hi
  rw [((inputs n u v).2 j ?_)]
  · exact (fresh n).1 _ hi
  intro i le
  have := earlier le
  unfold position address
  omega

theorem blank (n : Nat) (u v : Data) (i : Int) (hi : 12-address n < i) :
    board n u v i = false := by
  have not_data (j : Nat) (_ : j ≤ n) :
      i ≠ position n j ∧ i ≠ position n j+4 := by
    unfold position
    have z : address j ≤ 0 := by unfold address;omega
    omega
  rw [(inputs n u v).2 i not_data,stride,atSite]
  have e := Cascade.ahead clock 12 (right true false) (36*slot n)
    (12-(address n+i)) (by omega)
  rw [Cascade.frame,show 12+(↑(36*slot n):Int)-(12-(address n+i)) =
    address n+i+↑(36*slot n) by omega] at e
  exact e

/-- One background, including the phase of the period, for all
array sizes, addresses and input words. -/
theorem backgrounds :
    ∃ a p : Nat, 0 < p ∧ a+p ≤ 53+2^72 ∧
      ∀ n : Nat, ∀ u v : Data,
        (∀ i : Int, i ≤ -(a:Int) →
          board n u v (i-p) = board n u v i ∧ board n u v i = clock i) ∧
        (∀ i : Int, 12-address n < i → board n u v i = false) := by
  obtain ⟨a,p,hp,le,eq⟩ := fixed_tails
  refine ⟨a+1,p,hp,by omega,fun n u v => ⟨?_,blank n u v⟩⟩
  intro i lo
  have same (j : Int) (neg : j < 0) : board n u v j = clock j :=
    ((left n u v).1 _ neg).trans ((initialized true false).1 _ neg).symm
  rw [same i (by omega),same (i-p) (by omega)]
  exact ⟨((eq true false).1 i (by omega)).1,rfl⟩

/-- Each loaded array repeats on its own. A common period restores
all the initial two-bit words and their individual programs. -/
theorem synchronized (le : i ≤ n) (u v : Data) (m : Nat) :
    Window (atSite (front (board n u v) (period (slot n)*m)) (position n i))
      (slot i+1) (u i) (v i) := by
  apply (local_window le u v).same
  intro j lo _
  have t := dyadic (board n u v) (12-address n) (blank n u v) (radius (slot i)) 0
    (period (slot n)*m) (Nat.dvd_trans (divides le) (Nat.dvd_mul_right ..))
    (position n i+j) (by unfold radius position address;omega)
  simpa [front,run,atSite] using t

/-- Every input pair in the array drives its own two gates. The
number of intervening rounds can grow with the chosen address. -/
theorem many (le : i ≤ n) (u v : Data) (m k : Nat) (cap : 3*k ≤ slot i) :
    let t := period (slot n)*m
    let z := atSite (front (board n u v) t) (position n i)
    let j := -14-48*(k:Int)
    let d := 32+108*k
    z 0 = u i ∧ z 4 = v i ∧
    front z 5 0 = (u i ^^ v i) ∧ front z 5 4 = v i ∧
    run z d j = (!(u i) && v i) ∧ run z d (j+4) = (u i && !(v i)) := by
  have w := synchronized le u v m
  exact ⟨w.cells.1,w.cells.2.1,w.cells.2.2.1,w.cells.2.2.2,w.output k (by omega)⟩

end Rule30.PhaseReader.Memory.Route.Cycle
