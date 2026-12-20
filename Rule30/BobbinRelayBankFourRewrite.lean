import Rule30.BobbinRelayBankFourReplay

/-!
A diagnostic overwrite of a completed prefix, after its latest active
write and before its first replay. One cell per chosen address suffices
to redirect the entire nonnegative moving frame for all subsequent
time. There is no claim the orbit can intervene in itself.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Bus
open Pulse
set_option Elab.async false

theorem constants (w v : Word) (j : Int) (k : Nat) (off : ∀ i < k, j ≠ site i) :
    program w k j = program v k j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases lo : j < port k
    · have a (u : Word) : program u (k+1) j = program u k j :=
        Deck.same _ (Nat.le_succ k) _ (by rw [fixed];exact lo)
      rw [a,a,ih (fun i h => off i (by omega))]
    by_cases hi : port k+42 ≤ j
    · have b (u : Word) : program u (k+1) j=false := by
        apply Deck.beyond
        rw [fixed]
        exact hi
      rw [b,b]
    let r : Fin 42 := ⟨(j-port k).toNat,by omega⟩
    have e : j=port k+r.val := by dsimp [r];omega
    have ne : r.val ≠ 27 := by have l := off k (by omega); unfold site at l;omega
    have atPort (u : Word) : program u (k+1) j=(code false).testBit r.val := by
      have a := Deck.stone (assemble u) (Nat.lt_succ_self k) r.val r.isLt
      rw [fixed] at a
      rw [e]
      exact a.trans ((literal (u k) r).trans (if_neg ne))
    rw [atPort,atPort]

theorem Prefix.stored {w : Word} {x : Row} {n i : Nat} (h : Prefix w x n)
    (le : i ≤ n) : cell x (span n) (site i) = w i := by
  have high := mono le
  have lo := bound i
  have endpt := strict (show n < n+1 by omega)
  have e := h.repeated (j:=site i) (t:=0) (by unfold site;omega)
    (by unfold site;omega) (by omega)
  rw [Nat.add_zero,start,h _ (by unfold site;omega)] at e
  exact e.trans (load _ (show i < n+1 by omega))

def place (x : Row) (t : Nat) (v : Word) : Nat → Row
  | 0 => x
  | k+1 => fun j => if j=site k+t then v k else place x t v k j

def edited (x : Row) (n : Nat) (v : Word) :=
  place (run x (span n)) (span n) v (n+1)

theorem written (x : Row) (v : Word) (t : Nat) {i k : Nat} (lt : i < k) :
    place x t v k (site i+t)=v i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · subst i; simp [place]
    have a := strict (show i<k by omega)
    simp only [place,if_neg (show site i+t ≠ site k+t by unfold site;omega),ih (by omega)]

theorem untouched (x : Row) (v : Word) (t : Nat) (k : Nat) (j : Int)
    (off : ∀ i < k, j ≠ site i+t) :
    place x t v k j=x j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [place,if_neg (off k (by omega)),ih (fun i l => off i (by omega))]

theorem precise {w : Word} {x : Row} {n : Nat} (h : Prefix w x n) (v : Word) (j : Int) :
    edited x n v j ≠ run x (span n) j ↔ ∃ i ≤ n, j=site i+span n ∧ w i ≠ v i := by
  constructor
  · intro ne
    by_cases p : ∃ i < n+1, j=site i+span n
    · obtain ⟨i,lt,rfl⟩ := p
      refine ⟨i,by omega,rfl,?_⟩
      rw [edited,written _ _ _ lt] at ne
      exact fun eq => ne ((h.stored (i:=i) (by omega)).trans eq).symm
    exact False.elim (ne (untouched _ _ _ _ _ (fun i l e => p ⟨i,l,e⟩)))
  · rintro ⟨i,le,rfl,ne⟩
    rw [edited,written _ _ _ (show i < n+1 by omega)]
    exact fun eq => ne ((h.stored le).symm.trans eq.symm)

theorem sameFrame {w v : Word} {x y : Row} {n : Nat} (h : Prefix w x n)
    (g : Prefix v y n) (tail : ∀ j ≥ port (n+1), x j=y j) (j : Int) (lo : 0 ≤ j) :
    edited x n v (j+span n) = cell y (span n) j := by
  by_cases address : ∃ i ≤ n, j=site i
  · obtain ⟨i,l,rfl⟩ := address
    rw [edited,written _ _ _ (show i<n+1 by omega),g.stored l]
  have off : ∀ i < n+1, j ≠ site i := fun i l e => address ⟨i,by omega,e⟩
  rw [edited,untouched _ _ _ _ _ (fun i l a => off i l (by omega))]
  by_cases right : j ≤ port n+42
  · have e := h.repeated lo right (show 0 ≤ span n by omega)
    have d := g.repeated lo right (show 0 ≤ span n by omega)
    have b : j < port (n+1) := by have := strict (show n<n+1 by omega);omega
    rw [Nat.add_zero,start,h _ b] at e
    rw [Nat.add_zero,start,g _ b] at d
    rw [d]
    unfold cell at e
    rw [e]
    exact constants _ _ _ _ off
  unfold cell
  apply light_cone
  intro u l _
  by_cases r : port (n+1) ≤ u
  · exact tail _ r
  rw [h _ (by omega),g _ (by omega)]
  apply constants
  intro i hi
  have := mono (show i ≤ n by omega)
  unfold site
  omega

theorem redirect {w v : Word} {x y : Row} {n : Nat} (h : Prefix w x n)
    (g : Prefix v y n) (tail : ∀ j ≥ port (n+1), x j=y j)
    {j : Int} (lo : 0 ≤ j) (t : Nat) :
    run (edited x n v) t (j+↑(span n+t)) = cell y (span n+t) j := by
  unfold cell
  rw [run_add y]
  apply light_cone
  intro u l _
  have a := sameFrame h g tail (u-span n) (by omega)
  unfold cell at a
  rw [show u-↑(span n)+↑(span n)=u by omega] at a
  exact a

theorem allLater (w v : Word) (n : Nat) (tail : ∀ i > n, w i=v i)
    {j : Int} (lo : 0 ≤ j) (t : Nat) :
    run (edited (feed w) n v) t (j+↑(span n+t)) = cell (feed v) (span n+t) j :=
  redirect (infinitePrefix _ _) (infinitePrefix _ _)
    (fun j l => away w v (k:=n+1) tail j (Or.inr l)) lo t

/-- After one diagnostic write, the raw port reports every changed
bit at every later replay, interleaved with all the unaffected bits. -/
theorem reread (w v : Word) (n : Nat) (tail : ∀ i > n, w i=v i)
    {m i : Nat} (h : n ≤ m) (le : i ≤ m) :
    run (edited (feed w) n v) (event m i-span n) (3+↑(event m i)) = v i := by
  have early := dates h
  have len := long m
  have start := long n
  unfold date at early
  have a := allLater w v n tail (j:=3) (by decide) (event m i-span n)
  rw [Nat.add_sub_of_le (show span n ≤ event m i by unfold event;omega)] at a
  exact a.trans (tape v m i le)

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Bus
