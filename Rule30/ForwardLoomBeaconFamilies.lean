import Rule30.ForwardLoomBeaconIntervention

/-! For every position there are equal-length examples of both
outcomes. Delays and the number of subsequent marked jobs are
independent. An arbitrary amount of space can lie between the
first two occupied slots. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Source (tape writes tails)
open Watched.Control.Seven.Edge.Sound.Port (West)

def family (n m k : Nat) (v : Bool) : List Job :=
  List.replicate n none ++ some v ::
  (List.replicate m none ++ some (!v) :: (tails (3*k)).map some)

variable {xs ys : List Job} {f g : Stream} {n : Nat}

theorem adjacent (h : ∀i<n,f i=g i) : West (row f) (row g) (cut n) := by
  induction n with
  | zero =>
    intro i l
    rw [row,row,if_pos l,if_pos l]
  | succ n ih =>
    intro i l
    by_cases a : i≤cut n
    · exact ih (fun j r => h j (by omega)) i a
    rw [entry f n i (by omega) l,entry g n i (by omega) l,h _ (by omega)]

theorem prefixAgreement (l : n≤xs.length) (r : n≤ys.length)
    (a : ∀i<n,xs[i]?=ys[i]?) : West (load xs) (load ys) (cut n) := by
  have u := ((encoded xs).trim (monotone (show n≤xs.length+1 by omega))).symm
  have v := (encoded ys).trim (monotone (show n≤ys.length+1 by omega))
  exact (u.trans (adjacent (fun j h => by rw [schedule,schedule,a _ h]))).trans v

theorem separate (l : n≤xs.length) (r : n≤ys.length)
    (a : xs[n]?=ys[n]?) (i : Int) (u : cut n<i) (w : i≤cut (n+1)) :
    load xs i=load ys i := by
  rw [present l _ u w,present r _ u w,schedule,schedule,a]

theorem dimensions (n m k : Nat) (v : Bool) :
    (family n m k v).length=n+m+2+9*k := by
  simp [family,Source.length];omega

theorem erase (n : Nat) (xs : List Job) :
    writes (List.replicate n none ++ xs)=writes xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

theorem keeps (w : Word) : writes (w.map some)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [writes] using ih

theorem mask (n m k : Nat) (v : Bool) :
    writes (family n m k v)=Source.output v k := by
  rw [family,erase]
  change v::writes _=_
  rw [erase]
  change v::(!v)::writes _=_
  rw [keeps];rfl

theorem chosen (n m k : Nat) (v : Bool) : Preset (load (family n m k v)) n v := by
  let xs := family n m k v
  have h : n<xs.length := by unfold xs;rw [dimensions];omega
  have p : ∀j<n,schedule xs j=none := by
    intro j l
    rw [schedule,show xs=family n m k v from rfl,family,List.getElem?_append_left (by simpa),
      List.getElem?_replicate,if_pos l]
    rfl
  have q : schedule xs n=some v := by
    rw [schedule,show xs=family n m k v from rfl,family,List.getElem?_append_right (by simp),
      List.length_replicate,Nat.sub_self]
    rfl
  refine ⟨West.trans (past p) ((encoded xs).trim (monotone (by omega))),?_⟩
  have e := present (xs:=xs) (Nat.le_of_lt h)
  rw [q] at e
  exact e

theorem unbounded (n : Nat) : n<date n ∧ n<count n ∧ n<position n true := by
  unfold date count position epoch
  rw [show age (some true)=98 from rfl]
  omega

end Rule30.ForwardLoom.Beacon
