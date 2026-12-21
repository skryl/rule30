import Rule30.GridRevisitMajorityHigherShiftWordSite

/-!
Literal values on an arbitrary number of equally spaced initial
sites. The loader uses a triangular encoding. For each new site it
tests the row with all remaining digits zero, chooses a single
digit, and continues. The other cells may depend on earlier bits.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open RingScan (Tape)
open LampStop.Borrow.Script (Job)
set_option maxHeartbeats 1400000
set_option Elab.async false

def pin (t r : Nat) (v : List Job) (n k : Nat) :=
  address t r (List.replicate n false) v k

def Placed (F : List Bool → Row) (t r : Nat) (v : List Job) :=
  ∀{w z : List Bool},w.length=z.length → ∀u : List Bool,
    Rightmost (F (u++false::w)) (F (u++true::z)) (address t r (u++false::w) v u.length)

variable {F : List Bool → Row} {t r n : Nat} {v : List Job} {u w z : List Bool}

theorem atLength (t r : Nat) (v : List Job) (k : Nat) (e : w.length=n) :
    address t r w v k=pin t r v n k := by
  rw [pin,address,address,aligned (w:=w) (z:=List.replicate n false) t r v (by simp [e])]

theorem beforePin (t r : Nat) (v : List Job) (n : Nat) {i j : Nat} (l : i<j) :
    pin t r v n j<pin t r v n i := by unfold pin address;omega

theorem Placed.head (h : Placed F t r v) (e : w.length=z.length) (a : u.length+1+w.length=n) :
    Rightmost (F (u++false::w)) (F (u++true::z)) (pin t r v n u.length) := by
  have q := h e u
  rw [atLength _ _ _ _ (n:=n) (by simp;omega)] at q
  exact q

theorem Placed.shared (h : Placed F t r v) {i : Int} (e : w.length=z.length)
    (a : u.length+w.length=n) (l : pin t r v n u.length<i) :
    F (u++w) i=F (u++z) i := by
  induction w generalizing u z with
  | nil => cases z <;> simp_all
  | cons b w ih =>
    cases z with
    | nil => simp at e
    | cons c z =>
      simp only [List.length_cons,Nat.succ.injEq] at e a
      by_cases g : b=c
      · subst c
        have d := beforePin t r v n (i:=u.length) (j:=(u++[b]).length) (by simp)
        simpa only [List.append_assoc,List.singleton_append] using
          ih (u:=u++[b]) e (by simp;omega) (by omega)
      cases b <;> cases c
      · contradiction
      · exact (h.head e (u:=u) (by omega)).2 _ l
      · exact ((h.head e.symm (u:=u) (by omega)).2 _ l).symm
      contradiction

def select (F : List Bool → Row) (t r : Nat) (v : List Job) (n : Nat)
    (s : Tape) (u : List Bool) (m : Nat) :=
  F (u++false::List.replicate m false) (pin t r v n u.length) ^^ s u.length

def append (F : List Bool → Row) (t r : Nat) (v : List Job) (n : Nat) (s : Tape) :
    List Bool → Nat → List Bool
  | u,0 => u
  | u,m+1 => append F t r v n s (u++[select F t r v n s u m]) m

def encode (F : List Bool → Row) (t r : Nat) (v : List Job) (n : Nat) (s : Tape) :=
  append F t r v n s [] n

theorem Placed.pick (h : Placed F t r v) (s : Tape) (u w : List Bool) (m : Nat)
    (l : w.length=m) (a : u.length+1+m=n) :
    F (u++select F t r v n s u m::w) (pin t r v n u.length)=s u.length := by
  have p := (h.head (w:=List.replicate m false) (z:=w) (u:=u) (n:=n)
    (by simp [l]) (by simp [a])).1
  have d : F (u++false::List.replicate m false) (pin t r v n u.length)=
      F (u++false::w) (pin t r v n u.length) := by
    simpa only [List.append_assoc,List.singleton_append] using
      h.shared (u:=u++[false]) (w:=List.replicate m false) (z:=w) (n:=n)
        (by simp [l]) (by simp [a]) (beforePin _ _ _ _ (i:=u.length) (by simp))
  rw [select]
  have g (a b : Bool) (X : Bool → Bool) (p : a≠X true) (d : a=X false) :
      X (a ^^ b)=b := by
    cases a <;> cases b <;> simp at p d ⊢ <;> first | exact p | exact d
  exact g _ _ (fun a=>F (u++a::w) (pin t r v n u.length)) p d

theorem Placed.append (h : Placed F t r v) (s : Tape) (u : List Bool) (m : Nat)
    (a : u.length+m=n) :
    ∃w : List Bool,w.length=m ∧ Word.append F t r v n s u m=u++w ∧
      ∀j,u.length≤j → j<n → F (u++w) (pin t r v n j)=s j := by
  induction m generalizing u with
  | zero => exact ⟨[],rfl,by simp [Word.append],by intro j _ _;omega⟩
  | succ m ih =>
    let b := select F t r v n s u m
    obtain ⟨w,g,d,q⟩ := ih (u++[b]) (by simp;omega)
    simp only [List.append_assoc,List.singleton_append,List.length_append,
      List.length_singleton] at d q
    refine ⟨b::w,by simp [g],d,?_⟩
    intro j l e
    by_cases c : j=u.length
    · subst j;exact h.pick s u w m g (by omega)
    exact q j (by omega) e

theorem Placed.load (h : Placed F t r v) (n : Nat) (s : Tape) :
    let w := encode F t r v n s
    w.length=n ∧ ∀j<n,F w (pin t r v n j)=s j := by
  obtain ⟨w,d,g,q⟩ := h.append (n:=n) s [] n (by simp)
  simp only [List.nil_append,List.length_nil] at g q
  rw [encode,g]
  exact ⟨d,fun j l=>q j (Nat.zero_le _) l⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
