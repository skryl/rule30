import Rule30.Diagonal

/-!
The three first-digit choices of Diagonal.turn generate a free monoid.
A word of n choices is distinguished by its action on words of n+1
digits. In a physical run the choices are the observed carries, not
additional inputs. Any two distinct carry histories can be told apart
by attaching a common finite suffix to the initial programs.
-/
namespace Rule30.Diagonal.Sections

inductive Key where
  | reflect | add | complement
deriving DecidableEq, Repr

def classify (q : Digit) : Key :=
  if q.1 then .complement else if q.2 then .add else .reflect

def digit : Key → Digit
  | .reflect => zero
  | .add => (false,true)
  | .complement => (true,false)

def enc (k : Key) (u : Tape) : Tape
  | 0 => send (u 0) (digit k)
  | t+1 => send (u (t+1)) (enc k u t)

def dec (k : Key) (v : Tape) : Tape
  | 0 => takeBack (v 0) (digit k)
  | t+1 => takeBack (v (t+1)) (v t)

theorem left (k : Key) (u : Tape) : dec k (enc k u) = u := by
  have h (a q : Digit) : takeBack (send a q) q = a := by
    simp [takeBack,send,localRule,Bool.xor_assoc]
  funext i
  cases i with
  | zero => exact h _ _
  | succ i => exact h _ _

theorem right (k : Key) (u : Tape) : enc k (dec k u) = u := by
  have h (a q : Digit) : send (takeBack a q) q = a := by
    simp [takeBack,send,localRule,Bool.xor_assoc]
  funext i
  induction i with
  | zero => exact h _ _
  | succ i ih => rw [enc,dec,ih,h]

/-- The most recent carry is at the head of the list. -/
def applyKeys : List Key → Tape → Tape
  | [], u => u
  | k::ks, u => enc k (applyKeys ks u)

def reverseKeys : List Key → Tape → Tape
  | [], u => u
  | k::ks, u => reverseKeys ks (dec k u)

theorem invert (ks : List Key) (u : Tape) :
    reverseKeys ks (applyKeys ks u) = u ∧ applyKeys ks (reverseKeys ks u) = u := by
  induction ks generalizing u with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    constructor
    · rw [reverseKeys,applyKeys,left,(ih u).1]
    rw [applyKeys,reverseKeys,(ih _).2,right]

def Same (m : Nat) (u v : Tape) := ∀ i < m, u i = v i
variable {m n : Nat} {u v : Tape} {k : Key}

theorem Same.encode (h : Same m u v) (k : Key) : Same m (enc k u) (enc k v) := by
  intro i hi
  induction i with
  | zero => rw [enc,enc,h _ hi]
  | succ i ih => rw [enc,enc,h _ hi,ih (by omega)]

theorem Same.decode (h : Same m u v) (k : Key) : Same m (dec k u) (dec k v) := by
  intro i hi
  cases i with
  | zero => rw [dec,dec,h _ hi]
  | succ i => rw [dec,dec,h _ hi,h _ (by omega)]

theorem Same.forward (h : Same m u v) (ks : List Key) :
    Same m (applyKeys ks u) (applyKeys ks v) := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact ih.encode k

theorem Same.backward (h : Same m u v) (ks : List Key) :
    Same m (reverseKeys ks u) (reverseKeys ks v) := by
  induction ks generalizing u v with
  | nil => exact h
  | cons k ks ih => exact ih (h.decode k)

def mark : Digit := (true,true)
def impulse : Tape
  | 0 => mark
  | _+1 => zero

def Ends (u : Tape) (n : Nat) := u n = mark ∧ ∀ j > n, u j = zero

theorem Ends.step (h : Ends u n) (k : Key) : Ends (dec k u) (n+1) := by
  constructor
  · rw [dec,h.1,h.2 _ (by omega)]; rfl
  intro j hj
  cases j with
  | zero => omega
  | succ j => rw [dec,h.2 _ (by omega),h.2 _ (by omega)];rfl

theorem Ends.progress (h : Ends u n) (ks : List Key) :
    Ends (reverseKeys ks u) (n+ks.length) := by
  induction ks generalizing u n with
  | nil => exact h
  | cons k ks ih =>
    rw [List.length_cons,show n+(ks.length+1)=n+1+ks.length by omega]
    exact ih (h.step k)

theorem atEnd (ks : List Key) : Ends (reverseKeys ks impulse) ks.length := by
  have start : Ends impulse 0 :=
    ⟨rfl,fun j hj => by cases j with | zero => omega | succ => rfl⟩
  simpa using start.progress ks

def rotate : Key → Key
  | .reflect => .add
  | .add => .complement
  | .complement => .reflect

def spin : Nat → Key → Key
  | 0, k => k
  | n+1, k => spin n (rotate k)

theorem spin_injective (n : Nat) (a b : Key) (h : spin n a = spin n b) : a = b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    have e := ih _ _ h
    cases a <;> cases b <;> first | rfl | contradiction

/-- A 3 followed by zeroes moves one digit under the inverse. The digit
directly behind it remembers the previous carry by a three-cycle. -/
theorem Ends.behind (h : Ends u (n+1)) (ks : List Key) :
    classify (reverseKeys ks u (n+ks.length)) = spin ks.length (classify (u n)) := by
  induction ks generalizing u n with
  | nil => rfl
  | cons k ks ih =>
    rw [reverseKeys,List.length_cons,show n+(ks.length+1)=n+1+ks.length by omega,
      ih (h.step k),dec,h.1,spin]
    have table (q : Digit) : classify (takeBack mark q) = rotate (classify q) := by
      rcases q with ⟨a,b⟩
      cases a <;> cases b <;> rfl
    rw [table]

theorem tailKey (k : Key) (ks : List Key) :
    classify (reverseKeys (k::ks) impulse ks.length) = spin (ks.length+1) k := by
  have start : Ends impulse 0 :=
    ⟨rfl,fun j hj => by cases j with | zero => omega | succ => rfl⟩
  have h := (start.step k).behind ks
  have eq : classify (dec k impulse 0) = rotate k := by cases k <;> rfl
  rw [Nat.zero_add,eq] at h
  exact h


private theorem probe {a b : List Key}
    (agree : ∀ u, Same m (applyKeys a u) (applyKeys b u)) :
    Same m (reverseKeys a impulse) (reverseKeys b impulse) := by
  have h := (agree (reverseKeys a impulse)).backward b
  rw [(invert a impulse).2,(invert b _).1] at h
  exact fun i hi => (h i hi).symm

private theorem lengths {a b : List Key} (ha : a.length < m) (hb : b.length < m)
    (agree : ∀ u, Same m (applyKeys a u) (applyKeys b u)) : a.length = b.length := by
  have h := probe agree
  rcases Nat.lt_trichotomy a.length b.length with lt|eq|gt
  · have bad := h _ hb
    rw [(atEnd b).1,(atEnd a).2 _ lt] at bad
    contradiction
  · exact eq
  have bad := h _ ha
  rw [(atEnd a).1,(atEnd b).2 _ gt] at bad
  contradiction

/-- The test only needs the first m digits, even when the action is on
infinite tapes. The proof recovers the most recent carry and cancels it. -/
theorem free (a b : List Key) (ha : a.length < m) (hb : b.length < m)
    (agree : ∀ u, Same m (applyKeys a u) (applyKeys b u)) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero (lengths ha hb agree).symm).symm
  | cons k ks ih =>
    have len := lengths ha hb agree
    cases b with
    | nil => simp at len
    | cons l ls =>
      simp only [List.length_cons,Nat.succ.injEq] at len ha hb
      have get := congrArg classify (probe agree ks.length (by omega))
      rw [tailKey,show reverseKeys (l::ls) impulse ks.length =
        reverseKeys (l::ls) impulse ls.length by rw [len],tailKey,len] at get
      have eq := spin_injective _ _ _ get
      subst l
      apply congrArg (List.cons k)
      apply ih _ (by omega) (by omega)
      intro u
      have small := (agree u).decode k
      rwa [applyKeys,applyKeys,left,left] at small

def drop (u : Tape) (n : Nat) : Tape := fun j => u (n+j)

theorem cut (u : Tape) (d : Nat) :
    drop (turn u) (d+1) = enc (classify (turn u d)) (drop u (d+1)) := by
  have same (a q : Digit) : send a (digit (classify q)) = send a q := by
    rcases q with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  funext i
  induction i with
  | zero => exact (same _ _).symm
  | succ i ih =>
    unfold drop at *
    rw [← Nat.add_assoc,turn,enc,ih,← Nat.add_assoc]

def keys (u : Tape) (d : Nat) : Nat → List Key
  | 0 => []
  | n+1 => classify (powers u (n+1) d) :: keys u d n

theorem count (u : Tape) (d n : Nat) : (keys u d n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [keys,ih]

theorem sectionAt (u : Tape) (d n : Nat) :
    drop (powers u n) (d+1) = applyKeys (keys u d n) (drop u (d+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [keys,applyKeys,powers,cut,ih]

theorem Same.step (h : Same m u v) : Same m (turn u) (turn v) := by
  intro i hi
  induction i with
  | zero => rw [turn,turn,h _ hi]
  | succ i ih => rw [turn,turn,h _ hi,ih (by omega)]

theorem Same.many (h : Same m u v) (n : Nat) : Same m (powers u n) (powers v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step

theorem Same.carries (h : Same m u v) (d : Nat) (hd : d < m) (n : Nat) :
    keys u d n = keys v d n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [keys,keys,h.many _ _ hd,ih]


def build (w : List Digit) := (encoding (fun _ => w)).row []

def observe (w : List Digit) (n t : Nat) :=
  (run (build w) (n+t) (↑n-t-1),run (build w) (n+t) (↑n-t))

theorem observe_eq (w : List Digit) (n t : Nat) :
    observe w n t = powers (initial w) n t :=
  (spaceTime (Commands.assembly_left (fun _ => w) (fun _ => []) [])
    (blank (fun _ => w) []) n t).symm

private theorem extended (a : List Digit) {d : Nat} (h : a.length = d+1)
    (tape : Tape) (n : Nat) (i : Nat) (hi : i < n+1) :
    observe (a ++ List.ofFn (fun j : Fin (n+1) => tape j.val)) n (d+1+i)
      = applyKeys (keys (initial a) d n) tape i := by
  let w := List.ofFn (fun j : Fin (n+1) => tape j.val)
  have first : Same (d+1) (initial (a++w)) (initial a) := by
    intro j hj
    simp [initial,List.getElem?_append_left (show j < a.length by omega)]
  have after : Same (n+1) (drop (initial (a++w)) (d+1)) tape := by
    intro j hj
    change (a++w)[d+1+j]?.getD _ = _
    have lt : j < w.length := by rw [show w.length=n+1 by exact List.length_ofFn]; exact hj
    rw [List.getElem?_append_right (show a.length ≤ d+1+j by omega),
      show d+1+j-a.length=j by omega, List.getElem?_eq_getElem lt]
    exact List.getElem_ofFn _
  rw [observe_eq]
  change drop (powers (initial (a++w)) n) (d+1) i = _
  rw [sectionAt,first.carries d (by omega)]
  exact after.forward _ _ hi

/-- Carry histories come from the two original programs. They are not
extra controls. Distinct histories imply a common suffix of n+1 digits
whose two ordinary Rule 30 runs disagree on an adjacent pair of sites.
Appending that suffix preserves both histories. -/
theorem distinguish (a b : List Digit) (d n : Nat)
    (ha : a.length = d+1) (hb : b.length = d+1)
    (ne : keys (initial a) d n ≠ keys (initial b) d n) :
    ∃ w : List Digit, w.length = n+1 ∧ ∃ i < n+1,
      observe (a++w) n (d+1+i) ≠ observe (b++w) n (d+1+i) := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply free (m:=n+1) _ _ (by rw [count];omega) (by rw [count];omega)
  intro tape i hi
  rw [← extended a ha tape n i hi,← extended b hb tape n i hi]
  exact Classical.byContradiction fun bad =>
    no ⟨List.ofFn (fun j : Fin (n+1) => tape j.val),List.length_ofFn,i,hi,bad⟩

end Rule30.Diagonal.Sections
