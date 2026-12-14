import Rule30.CookQueue

/-!
For any fixed alarm on a moving row that stays admissible after a
delay of m ticks, the starting phases it accepts form initial
segments on the m residue classes. No uniform algorithm for finding
the finite table from a description of the alarm is asserted.
-/

namespace Rule30.Cook.Cutoff
open Ruler (frame)
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)

def sees (A : Nat → Row → Prop) (x : Row) := ∃ t, A t (frame x t)
def stable (m : Nat) (A : Nat → Row → Prop) :=
  ∀ t x, A t x → A (m+t) x

def accepts (limit : Option Nat) (q : Nat) : Bool :=
  match limit with
  | none => true
  | some n => decide (q<n)

def check (cs : List (Option Nat)) (a : Nat) :=
  accepts (cs[a%cs.length]?).join (a/cs.length)

/-- The first failure of a descending predicate is a cutoff. -/
theorem segment (P : Nat → Prop) (down : ∀ n, P (n+1) → P n) :
    ∃ c, ∀ n, (accepts c n=true ↔ P n) := by
  by_cases h : ∀ n, P n
  · exact ⟨none,fun n => iff_of_true rfl (h n)⟩
  obtain ⟨n,g⟩ := Classical.not_forall.mp h
  have least : ∃ b, ¬P b ∧ ∀ k<b, P k := by
    clear h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∀ k<n, P k
      · exact ⟨n,g,e⟩
      obtain ⟨k,z⟩ := Classical.not_forall.mp e
      exact ih k (Classical.byContradiction fun a => z (fun l => False.elim (a l)))
        (fun w => z (fun _ => w))
  obtain ⟨b,q,s⟩ := least
  refine ⟨some b,fun k => ?_⟩
  rw [accepts,decide_eq_true_eq]
  refine ⟨s k,fun v => ?_⟩
  have descend : ∀ d, P (b+d) → P b := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih => exact fun p => ih (down _ p)
  exact Nat.lt_of_not_ge fun le => q (descend (k-b) (by rwa [Nat.add_sub_of_le le]))

variable {A : Nat → Row → Prop} {m : Nat}

theorem stable.delay (s : stable m A) (t : Nat) (x : Row) (k : Nat) (h : A t x) :
    A (m*k+t) x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (m*k),Nat.add_assoc]
    exact s _ _ ih

theorem backwards (s : stable m A) (x : Row) (a : Nat) :
    sees A (frame x (a+m)) → sees A (frame x a) := by
  rintro ⟨t,g⟩
  exact ⟨m+t,by rw [←Ruler.add,←Nat.add_assoc,Ruler.add x (a+m)];exact s t _ g⟩

theorem finite (positive : 0<m) (s : stable m A) (x : Row) :
    ∃ cs : List (Option Nat), cs.length=m ∧ ∀ a, check cs a=true ↔ sees A (frame x a) := by
  have pieces (i : Fin m) : ∃ c, ∀ q, accepts c q=true ↔ sees A (frame x (i.val+m*q)) := by
    apply segment
    intro q
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact backwards s _ _
  let cells := fun i => Classical.choose (pieces i)
  refine ⟨List.ofFn cells,List.length_ofFn,fun a => ?_⟩
  simp only [check,List.length_ofFn]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact Nat.mod_lt _ positive),
    List.getElem_ofFn]
  have z := Classical.choose_spec (pieces ⟨a%m,Nat.mod_lt _ positive⟩) (a/m)
  dsimp only at z
  rw [Nat.mod_add_div] at z
  exact z

theorem queue (positive : 0<m) (s : stable m A) (p : Program) :
    ∃ cs : List (Option Nat), cs.length=m ∧
      ∀ w : Word, check cs (Queue.stamp p w)=true ↔ sees A ((Queue.code p).row w) := by
  obtain ⟨c,l,e⟩ := finite positive s (Queue.panel p).e.seed
  exact ⟨c,l,fun w => by rw [Queue.encoded,Queue.prepared];exact e _⟩

theorem ring (positive : 0<m) (s : stable m A) :
    ∃ cs : List (Option Nat), cs.length=m ∧
      ∀ w : Word, check cs (32*Ring.launch 0 w+1)=true ↔ sees A (Ring.code.row w) := by
  obtain ⟨c,l,e⟩ := finite positive s HeadPilot.seed
  exact ⟨c,l,fun w => by rw [Ring.encoded,Ring.row,HeadPilot.live];exact e _⟩

/-- Test a word on a prescribed set of possible origins. -/
def mask (D : Nat → Int → Prop) (w : Marker) (t : Nat) (x : Row) :=
  ∃ r, D t (r+t) ∧ w.present x 0 r

theorem searches (D : Nat → Int → Prop) (w : Marker) (x : Row) :
    sees (mask D w) x ↔ ∃ t i, D t i ∧ w.present x t i := by
  unfold sees mask
  apply exists_congr
  intro t
  simp only [Marker.translate,Nat.add_zero]
  constructor
  · rintro ⟨r,d,g⟩
    exact ⟨_,d,g⟩
  rintro ⟨i,d,g⟩
  exact ⟨i-t,by rwa [Int.sub_add_cancel],by rwa [Int.sub_add_cancel]⟩

theorem admissible {D : Nat → Int → Prop}
    (slide : ∀ t i, D t i → D (m+t) (i+m)) (w : Marker) : stable m (mask D w) := by
  rintro t x ⟨r,d,g⟩
  refine ⟨r,?_,g⟩
  rw [show r+↑(m+t:Nat)=r+t+↑m by omega]
  exact slide _ _ d

theorem clocked (F : Nat → Row → Prop) : stable m (fun t => F (t%m)) := by
  intro t x h
  rwa [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]

theorem cone (w : Marker) (l r : Int) (start : Nat) :
    stable m (mask (fun t i => start≤t ∧ l-t≤i ∧ i≤r+t) w) :=
  admissible (fun _ _ h => by omega) _

end Rule30.Cook.Cutoff
