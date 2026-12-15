import Rule30.ForwardLoomOrchardRails

/-! The rows themselves split into independent masks. For each
site at most one of the two arguments can affect that site. -/
namespace Rule30.ForwardLoom.Orchard
open Beacon (Job cut load)
open Beacon.Source (tape)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare (base)
open Watched.Control.Seven.Edge.Sound.Port (West)

def word (N d a b : Nat) := tape (slots N d a b)
def install (N d a b : Nat) := load (slots N d a b)

def split {α : Type} (x y z t : α) :=
  (x=y ∧ z=t) ∨ (x=z ∧ y=t)

theorem independent (N d a b j : Nat) :
    split (slots N d a b)[j]? (slots N d a 0)[j]?
      (slots N d 0 b)[j]? (slots N d 0 0)[j]? := by
  by_cases v : j<width N d
  · have h (r s : Nat) : (slots N d r s)[j]?=some (merge (left N d r) (right N d s) j) := by
      rw [slots,List.getElem?_append_left (by rw [sheetSize];exact v),
        List.getElem?_eq_getElem (by rw [sheetSize];exact v)]
      simp [sheet]
    rw [h,h,h,h]
    by_cases p : j=left N d a ∨ j=left N d 0
    · have r : j≠right N d b := by unfold left at p;unfold right;omega
      have u : j≠right N d 0 := by unfold left at p;unfold right;omega
      exact Or.inl (by simp [merge,r,u])
    have q := not_or.mp p
    exact Or.inr (by simp [merge,q.1,q.2])
  have h (r s : Nat) : (slots N d r s)[j]?=((tailWord d).map some)[j-width N d]? := by
    rw [slots,List.getElem?_append_right (by rw [sheetSize];omega),sheetSize]
  rw [h,h,h,h]
  exact Or.inl ⟨rfl,rfl⟩

variable {i : Int} {N d a b j : Nat}

theorem beyond (xs : List Job) (e : cut (xs.length+1)<i) : load xs i=false := by
  have h := Beacon.room (xs.length+1)
  rw [load,Encoding.row]
  dsimp only [Beacon.code]
  simp only [Beacon.decoded,List.length_ofFn]
  rw [if_neg (by omega),dif_neg (by unfold Beacon.span;omega)]
  simp [Period.read]

theorem initial (xs : List Job) (e : i≤cut 0) : load xs i=base i := by
  rw [←Beacon.encoded xs i (Int.le_trans e (Beacon.monotone (Nat.zero_le _))),
    Beacon.row,if_pos e]

theorem region {k : Nat} (e : cut 0<i) (l : i≤cut k) :
    ∃j<k,cut j<i ∧ i≤cut (j+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : cut k<i
    · exact ⟨k,by omega,h,l⟩
    obtain ⟨j,r,v⟩ := ih (by omega)
    exact ⟨j,by omega,v⟩

theorem localOnly (N d a b : Nat) (i : Int) :
    split (install N d a b i) (install N d a 0 i)
      (install N d 0 b i) (install N d 0 0 i) := by
  unfold install
  by_cases l : i≤cut 0
  · simp only [initial _ l]
    exact Or.inl ⟨rfl,rfl⟩
  by_cases u : cut (2*reserve N d+1)<i
  · have p (r s : Nat) : load (slots N d r s) i=false := beyond _ (by rw [slotCount];exact u)
    simp only [p]
    exact Or.inl ⟨rfl,rfl⟩
  obtain ⟨k,m,g,h⟩ := region (k:=2*reserve N d+1) (by omega) (show i≤_ by omega)
  have eq (r s t w : Nat) (e : (slots N d r s)[k]?=(slots N d t w)[k]?) :
      load (slots N d r s) i=load (slots N d t w) i :=
    Beacon.separate (by rw [slotCount];omega) (by rw [slotCount];omega) e _ g h
  rcases independent N d a b k with ⟨p,q⟩|⟨p,q⟩
  · exact Or.inl ⟨eq _ _ _ _ p,eq _ _ _ _ q⟩
  exact Or.inr ⟨eq _ _ _ _ p,eq _ _ _ _ q⟩

def maskA (N d a : Nat) : Row := fun i => install N d a 0 i ^^ install N d 0 0 i
def maskB (N d b : Nat) : Row := fun i => install N d 0 b i ^^ install N d 0 0 i

theorem assemble (N d a b : Nat) (i : Int) :
    install N d a b i=(install N d 0 0 i ^^ maskA N d a i ^^ maskB N d b i) ∧
      (maskA N d a i=false ∨ maskB N d b i=false) := by
  unfold maskA maskB
  exact (show ∀x y z t : Bool,split x y z t →
    x=(t ^^ (y ^^ t) ^^ (z ^^ t)) ∧ ((y ^^ t)=false ∨ (z ^^ t)=false)
    by unfold split;decide) _ _ _ _ (localOnly N d a b i)

end Rule30.ForwardLoom.Orchard
