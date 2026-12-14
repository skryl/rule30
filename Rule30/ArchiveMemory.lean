import Rule30.Archive

/-!
Inductive interface for a growing family of independently writable
windows. Ordinary evolution keeps every earlier window and copies the
current word. The copy becomes the new live window. Diagnostic writes
at a checkpoint can replace any earlier payload or the live word.
-/
namespace Rule30.Archive
open Fanout (seed width)
open Ruler (frame add origin)
open Channel (flipAt)

def payload (x : Row) : Row := fun j => if j < 0 then false else x j

structure Bank (n k : Nat) (x : Row) (old : Nat → Row) (w : List Bool) : Prop where
  length : w.length = n
  finite : Finite x n
  stored : ∀ i < k, ∀ j, guarded n i j → x (slot n i+j) = payload (old i) j
  live : ∀ j < (width n:Int), x (slot n k+j) = seed w j

def extend (k : Nat) (old : Nat → Row) (w : List Bool) (i : Nat) :=
  if i < k then old i else seed w

theorem left_blank (w : List Bool) (j : Int) (hj : j < 0) : seed w j = false := by
  simp [seed,Fanout.encoding,Encoding.row,hj,Period.read]

theorem unchanged (w : List Bool) : payload (seed w) = seed w := by
  funext j
  unfold payload
  split
  · exact (left_blank w _ (by omega)).symm
  rfl

theorem initial (w : List Bool) : Bank w.length 0 (seed w) (fun _ => seed w) w := by
  exact ⟨rfl, finite _, fun i hi => False.elim (by omega),
    fun j _ => by simp [slot,epoch]⟩

variable {n i k l : Nat} {x : Row} {w : List Bool} {u : Nat → Row}

private theorem preserve (i k : Nat) (a : i ≤ k) {j : Int} (g : guarded n i j) :
    lower n k ≤ slot n i+j := by
  have := monotone n a
  unfold lower slot
  unfold guarded at g
  omega

private theorem shift (x : Row) (s : Int) (t : Nat) (j : Int) :
    run x t (s+j) = run (fun b => x (s+b)) t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,show s+j-1=s+(j-1) by omega,
      show s+j+1=s+(j+1) by omega,ih,ih,ih]

/-- No assumption on cells between the listed windows. -/
theorem Bank.step (h : Bank n k x u w) :
    Bank n (k+1) (frame x (wait n (epoch n k))) (extend k u w) w := by
  refine ⟨h.length,h.finite.future _,?_,?_⟩
  · intro i hi j g
    have z := h.finite.refresh k 0 (slot n i+j) (preserve _ _ (by omega) g)
    rw [Nat.zero_add,origin] at z
    rw [z,extend]
    split
    · exact h.stored _ (by omega) _ g
    · rw [show i=k by omega,unchanged]
      exact h.live _ g.2
  · intro j hj
    let p := wait n (epoch n k)
    have a : 2^w.length ∣ p := by
      have := Fanout.room n
      rw [h.length]
      exact Nat.pow_dvd_pow 2 (by unfold span;omega)
    have d : slot n (k+1) + j + ↑p = slot n k + (j-↑p) := by
      unfold slot p
      rw [epoch]
      omega
    change run x p (slot n (k+1)+j+↑p) = seed w j
    rw [d,shift]
    have b : run (fun s => x (slot n k+s)) p (j-↑p) = run (seed w) p (j-↑p) :=
      light_cone (fun b lo hi => h.live b (by omega))
    rw [b,Fanout.left w p a _ (by rw [h.length];exact hj)]

/-- All old windows and their data persist through arbitrarily many
further appends. The latest word is used for every new one. -/
theorem Bank.grow (h : Bank n k x u w) (a : k ≤ l) :
    Bank n l (frame x (epoch n l-epoch n k)) (extend k u w) w := by
  induction l with
  | zero =>
    have eq : k=0 := by omega
    subst k
    rw [Nat.sub_self,origin]
    exact ⟨h.length,h.finite,fun i hi => False.elim (by omega),h.live⟩
  | succ l ih =>
    by_cases eq : k=l+1
    · subst k
      rw [Nat.sub_self,origin]
      exact ⟨h.length,h.finite,fun i hi j g => by
        rw [extend,if_pos hi];exact h.stored i hi j g,h.live⟩
    have le : k ≤ l := by omega
    have z := (ih le).step
    have fixed : extend l (extend k u w) w = extend k u w := by
      funext i
      unfold extend
      split
      · rfl
      rw [if_neg (by omega)]
    have := monotone n le
    rw [fixed,← add] at z
    rw [epoch,show epoch n l+wait n (epoch n l)-epoch n k =
        epoch n l-epoch n k+wait n (epoch n l) by omega]
    exact z

theorem standard (w : List Bool) (k : Nat) :
    Bank w.length k (frame (seed w) (epoch w.length k)) (fun _ => seed w) w := by
  have z := (initial w).grow (Nat.zero_le k)
  have eq : extend 0 (fun _ => seed w) w = fun _ => seed w := by
    funext i; simp [extend]
  rwa [eq,epoch,Nat.sub_zero] at z

/-- An overlay touches the payloads only, leaving every gap untouched. -/
def overlay (n : Nat) (u : Nat → Row) (x : Row) : Nat → Row
  | 0 => x
  | k+1 => fun j =>
      if slot n k ≤ j ∧ j < upper n k then u k (j-slot n k)
      else overlay n u x k j

theorem outside (n : Nat) (u : Nat → Row) (x : Row) (k : Nat) (j : Int)
    (p : ∀ i < k, j < slot n i ∨ upper n i ≤ j) : overlay n u x k j = x j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := p k (by omega)
    simp only [overlay]
    rw [if_neg (by omega)]
    exact ih (fun _ a => p _ (by omega))

theorem inside (n : Nat) (u : Nat → Row) (x : Row) (a : i < k)
    (j : Int) (lo : 0 ≤ j) (hi : j < width n) :
    overlay n u x k (slot n i+j) = u i j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [overlay]
    by_cases eq : i=k
    · subst k
      rw [if_pos (by unfold upper;omega),show slot n i+j-slot n i=j by omega]
    · have g := ordered n (show i < k by omega)
      rw [if_neg (by unfold lower at g;unfold slot; omega)]
      exact ih (by omega)

def install (n k : Nat) (x : Row) (v : Nat → Row) (w' : List Bool) :=
  overlay n (extend k v w') x (k+1)

theorem Bank.load (h : Bank n k x u w) (v : Nat → Row) (w' : List Bool)
    (size : w'.length=n) : Bank n k (install n k x v w') v w' := by
  let z := extend k v w'
  have off (i : Nat) (a : i ≤ k) (j : Int) (g : guarded n i j) (neg : j < 0) :
      install n k x v w' (slot n i+j) = x (slot n i+j) := by
    apply outside
    intro b hb
    by_cases lo : b < i
    · have := ordered n lo
      unfold upper lower slot at *
      omega
    by_cases eq : b = i
    · left;rw [eq];omega
    have := ordered n (show i < b by omega)
    unfold lower slot at *
    unfold guarded at g
    omega
  refine ⟨size,?_,?_,?_⟩
  · intro j hj
    rw [install,outside]
    · exact h.finite _ hj
    intro i _
    right
    unfold upper slot;omega
  · intro i a j g
    by_cases neg : j < 0
    · rw [off _ (by omega) _ g neg,h.stored _ a _ g,payload,payload,if_pos neg,if_pos neg]
    rw [install,inside n _ _ (by omega) j (by omega) g.2,extend,if_pos a,payload,if_neg neg]
  · intro j hi
    by_cases neg : j < 0
    · rw [install,outside, h.live _ hi,left_blank _ _ neg,left_blank _ _ neg]
      intro i a
      by_cases eq : i=k
      · left;rw [eq];omega
      have := ordered n (show i < k by omega)
      unfold upper lower slot at *
      omega
    rw [install,inside n _ _ (by omega) j (by omega) hi,extend,if_neg (by omega)]


theorem Bank.retrieved (h : Bank n k x u w) (a : i < k) (b : k ≤ l)
    (j : Int) (lo : 0 ≤ j) (hi : j < width n) :
    frame x (epoch n l-epoch n k) (slot n i+j) = u i j := by
  have p := (h.grow b).stored i (by omega) j ⟨by omega,hi⟩
  rwa [payload,if_neg (by omega),extend,if_pos a] at p

theorem Bank.fresh (h : Bank n k x u w) (a : k ≤ i) (b : i ≤ l)
    (j : Int) (g : guarded n i j) :
    frame x (epoch n l-epoch n k) (slot n i+j) = seed w j := by
  have z := h.grow (Nat.le_trans a b)
  by_cases lt : i<l
  · have p := z.stored i lt j g
    rwa [extend,if_neg (by omega),unchanged] at p
  · rw [show i=l by omega]
    exact z.live _ g.2

theorem Bank.compute (h : Bank n k x u w) (a : i < k) (b : k ≤ l)
    (v : List Bool) (len : v.length=n) (valid : u i = seed v)
    {t : Nat} (fits : 2*t ≤ epoch n i)
    (j : Int) (lo : 0 ≤ j) (hi : j < width n) :
    let y := frame x (epoch n l-epoch n k)
    run y t (slot n i+j-↑t) = run (seed v) t (j-↑t) := by
  have z := h.grow b
  subst n
  apply local_run v fits j lo hi
  intro r g
  rw [z.stored i (by omega) r g,extend,if_pos a,valid,unchanged]

def changed (u : Nat → Row) (i : Nat) (j : Int) := fun r =>
  if r=i then flipAt (u i) j else u r

theorem Bank.flip (h : Bank n k x u w) (a : i < k)
    (j : Int) (lo : 0 ≤ j) (hi : j < width n) :
    Bank n k (flipAt x (slot n i+j)) (changed u i j) w := by
  refine ⟨h.length,?_,?_,?_⟩
  · intro r hr
    have z : r ≠ slot n i+j := by unfold slot;omega
    simp [flipAt,z,h.finite r hr]
  · intro b lt r g
    by_cases eq : b=i
    · subst b
      have z := h.stored i lt r g
      by_cases neg : r < 0
      · simp [flipAt,show slot n i+r ≠ slot n i+j by omega,z,payload,neg]
      by_cases same : r=j
      · subst r
        simp [changed,flipAt,z,payload,neg]
      simp [changed,flipAt,show slot n i+r ≠ slot n i+j by omega,z,payload,neg,same]
    · have z : slot n b+r ≠ slot n i+j := by
        by_cases l : i < b
        · have p := ordered n l
          unfold lower upper slot at p
          unfold guarded at g
          unfold slot;omega
        have p := ordered n (show b<i by omega)
        unfold lower upper slot at p
        unfold guarded at g
        unfold slot;omega
      simp [changed,eq,flipAt,z,h.stored b lt r g]
  · intro r hr
    have p := ordered n a
    unfold upper lower slot at p
    have z : slot n k+r ≠ slot n i+j := by unfold slot;omega
    simp [flipAt,z,h.live r hr]

/-- A single-cell intervention persists at all later checkpoints while
the live word continues producing unedited new copies. -/
theorem Bank.survives (h : Bank n k x u w) (a : i < k)
    (j : Int) (lo : 0 ≤ j) (hi : j < width n) (b : k ≤ l) :
    let y := flipAt x (slot n i+j)
    let t := epoch n l-epoch n k
    frame y t (slot n i+j) ≠ frame x t (slot n i+j) ∧
    ∀ r ≥ k, r ≤ l → ∀ z, guarded n r z → frame y t (slot n r+z) = seed w z := by
  have alt := h.flip a j lo hi
  refine ⟨?_,fun r p q z g => alt.fresh p q _ g⟩
  rw [h.retrieved a b j lo hi,alt.retrieved a b j lo hi]
  simp [changed,flipAt]

end Rule30.Archive
