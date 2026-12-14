import Rule30.CompassQueueFilter

/-!
A finite-state receiver must avoid a short word throughout every
prefix still consistent with both answers. The prefix may differ
for every word. A synchronized receiver has a sharper linear bound.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter
variable {A Q W : Type}

def slice (s : Nat → A) (t : Nat) : Nat → List A
  | 0 => []
  | n+1 => s t :: slice s (t+1) n

theorem slice_add (s : Nat → A) (t k n : Nat) :
    slice s t (k+n) = slice s t k ++ slice s (t+k) n := by
  induction k generalizing t with
  | zero => simp [slice]
  | succ k ih =>
    rw [Nat.succ_add,slice,ih,slice,List.cons_append,show t+1+k=t+k.succ by omega]

theorem slice_eq {a b : Nat → A} {t n : Nat} (same : ∀ r<n, a (t+r)=b (t+r)) :
    slice a t n = slice b t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [slice,slice,show a t=b t by simpa using same 0 (by omega)]
    congr 1
    apply ih
    intro r hr
    rw [show t+1+r=t+(r+1) by omega]
    exact same _ (by omega)

/-- The first n letters of s are consistent with both outcomes. -/
def Pending (P : W → Prop) (feed : W → Nat → A) (s : Nat → A) (n : Nat) :=
  (∃ w, P w ∧ ∀ r<n, feed w r=s r) ∧ (∃ v, ¬P v ∧ ∀ r<n, feed v r=s r)

namespace Machine
variable (m : Machine Q A)

def state (s : Nat → A) (t : Nat) := m.read (some m.start) (slice s 0 t)

def fires (s : Nat → A) := ∃ t, m.state s t = none

def Exact (P : W → Prop) (feed : W → Nat → A) :=
  ∀ w, P w ↔ m.fires (feed w)

theorem state_add (s : Nat → A) (t n : Nat) :
    m.state s (t+n) = m.read (m.state s t) (slice s t n) := by
  rw [state,slice_add,Nat.zero_add,append,state]

theorem state_eq {a b : Nat → A} {n : Nat} (h : ∀ r<n, a r=b r) :
    m.state a n=m.state b n := by
  rw [state,state,slice_eq (t:=0) (a:=a) (b:=b) (by simpa using h)]

variable {m} {P : W → Prop} {feed : W → Nat → A}

theorem pending {s : Nat → A} {n : Nat} (e : m.Exact P feed) (h : Pending P feed s n) :
    m.Open (m.state s n) := by
  obtain ⟨⟨w,hp,hw⟩,⟨v,hn,hv⟩⟩ := h
  have off : m.state s n ≠ none := by
    intro f
    exact hn ((e v).mpr ⟨n,(m.state_eq hv).trans f⟩)
  obtain ⟨t,hit⟩ := (e w).mp hp
  have later : n≤t := by
    apply Nat.le_of_not_gt
    intro h
    apply off
    rw [←m.state_eq hw,show n=t+(n-t) by omega,state_add,hit,silent]
  rw [show t=n+(t-n) by omega,state_add,m.state_eq hw] at hit
  cases eq : m.state s n with
  | none => contradiction
  | some q => exact ⟨q,rfl,_,by rwa [eq] at hit⟩

/-- A common prefix leading to both answers can never contain this word. -/
theorem missing (e : m.Exact P feed) (L : List Q) (all : ∀ q, m.Live q → q∈L) :
    ∃ w : List A, w.length ≤ L.length*(L.length+1)/2 ∧
      ∀ s t, Pending P feed s (t+w.length) → slice s t w.length ≠ w := by
  obtain ⟨w,len,kill⟩ := m.resolving L all
  refine ⟨w,len,?_⟩
  intro s t h eq
  have live := pending e h
  rw [state_add,eq] at live
  exact kill _ live

/-- With at most k possible live states at the beginning of the tested
word the quadratic bound drops to n+(n−1)+...+(n−k+1). -/
theorem missing_from (e : m.Exact P feed) (L : List Q) (all : ∀ q, m.Live q → q∈L)
    (X : List Q) :
    ∃ w : List A, w.length ≤ budget L.length X.length ∧
      ∀ s t, Pending P feed s (t+w.length) →
        (∃ q∈X, m.state s t = some q) → slice s t w.length ≠ w := by
  classical
  let V := X.filter (fun q => decide (m.Live q))
  obtain ⟨w,len,kill⟩ := m.compress L all X.length V (List.length_filter_le ..)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  refine ⟨w,len,?_⟩
  rintro s t h ⟨q,hq,g⟩ eq
  have live := pending e h
  rw [state_add,eq,g] at live
  obtain ⟨r,hr,a⟩ := m.earlier live
  cases hr
  exact kill _ (List.mem_filter.mpr ⟨hq,decide_eq_true a⟩) live

/-- If the earlier observations are identical then there is just one
starting state. For every fixed prefix the next n samples must omit
some continuation from the still undecided traces. -/
theorem missing_after (e : m.Exact P feed) (L : List Q) (all : ∀ q, m.Live q → q∈L)
    (a : Nat → A) (u : Nat) :
    ∃ w : List A, w.length ≤ L.length ∧
      ∀ s, Pending P feed s (u+w.length) →
        (∀ r<u, s r = a r) → slice s u w.length ≠ w := by
  cases h : m.state a u with
  | none =>
    refine ⟨[],by simp,?_⟩
    intro s hp eq
    have live := pending e hp
    rw [List.length_nil,Nat.add_zero,m.state_eq eq,h] at live
    obtain ⟨q,hq,_⟩ := live
    contradiction
  | some q =>
    obtain ⟨w,len,miss⟩ := missing_from e L all [q]
    refine ⟨w,by simpa [budget] using len,?_⟩
    intro s hp eq
    exact miss s u hp ⟨q,by simp,(m.state_eq eq).trans h⟩

end Machine
end Rule30.Rotor.Front.Pair.Compass.Queue.Filter
