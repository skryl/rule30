import Rule30.TwoSixRailCost

/-!
A physical branch display ending at the target label. The current
low digit and table choose the label. Wait only for its unary
markers and, below the largest label, a single delimiter. No new
arithmetic digits are requested.
-/
namespace Rule30.Two.Six.Rail.Early
open Ray (Table Label)
open Ray.Field (Board Calibrated)
open Arithmetic (Agree)
open Log (Entry address)
open Pilot.Cone (Placed label)

variable {m : Nat}

def slots (q : Label m) := q.val+1+(if q.val<m then 1 else 0)
def size (q : Label m) := 3*slots q
def symbol (q : Label m) (i : Nat) : Nat := if i≤q.val then 6 else 7
def target (q : Label m) (j : Nat) := (symbol q (j/3)).testBit (j%3)

def find (s : Board) (i : Nat) (q : Label m) :=
  Transit.Front.find s.row 1 s.tap i 0 (target q) (size q)

def wait (s : Board) (i : Nat) (q : Label m) := 2^i*find s i q

def next (s : Board) (m : Nat) :=
  let p := Ray.ROM.decode s.read m
  let z := Log.current s (Ray.ROM.length m) m
  (select z.1 (Six.data z.2 0) (p z.1)).1

def announce (s : Board) :=
  let m := Log.arity s
  let o := Ray.ROM.length m
  wait s (address o (Log.limit s o)) (next s m)

variable {s b : Board} {i o : Nat} {p : Table m} {a : Entry m} {xs : List Nat}

theorem local_choice (h : Log.Loaded s p a) (f : Log.Holds s (Ray.ROM.length m) xs) :
    announce s=wait s (address (Ray.ROM.length m) xs.length) (Finite.step p a).1 := by
  rw [announce,h.arity]
  simp only [next,h.table,h.data.read,f.limit,Finite.step]

theorem response (h : Calibrated s) (i : Nat) (q : Label m) :
    find s i q<2^(size q) ∧
      ∀ j<size q, (s.after (wait s i q)).read (i+j)=target q j := by
  obtain ⟨l,g⟩ := h.rays.finds i 0 (size q) (target q)
  exact ⟨l,fun j a => (Log.probe h _).trans (g j a)⟩

theorem earliest (h : Calibrated s) (q : Label m) {k : Nat}
    (e : ∀ j<size q, (s.after (2^i*k)).read (i+j)=target q j) : find s i q≤k := by
  by_cases l : k<2^(size q)
  · have u : find s i q=k := h.rays.unique (n:=size q) (t:=0) (i:=i) l
      (fun j g => (Log.probe h _).symm.trans (e j g))
    exact Nat.le_of_eq u
  exact Nat.le_trans (Nat.le_of_lt (response h i q).1) (by omega)

theorem limits (h : Log.Holds s o xs) (q : Label m) :
    0<wait s (address o xs.length) q ∧
      wait s (address o xs.length) q<2^(address o xs.length+size q) := by
  let r := address o xs.length
  have a := (response h.good r q).1
  have b := (response h.good r q).2 0 (by unfold size slots;omega)
  have c : s.read r=true :=
    (show ∀ u v w : Bool, Log.triple u v w=7 → u=true by decide) _ _ _ h.endAt
  have d : target q 0=false := by simp [target,symbol]
  change 0<wait s r q ∧ wait s r q<2^(r+size q)
  constructor
  · by_cases j : wait s r q=0
    · rw [j,Log.after_zero,Nat.add_zero,c,d] at b;contradiction
    omega
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)

theorem displayed (h : Log.Holds s o xs) (q : Label m)
    (e : Agree (address o xs.length+size q) b.read
      (s.after (wait s (address o xs.length) q)).read) :
    Placed (Log.cell b o) 0 xs ∧
      ∀ j<slots q, Log.cell b o (xs.length+j)=symbol q j := by
  let r := address o xs.length
  have g (i : Nat) (l : i<r) : b.read i=s.read i :=
    (e i (by unfold r at *;omega)).trans (Log.keep h.good l _)
  constructor
  · intro j l
    have f : Log.cell b o j=Log.cell s o j := by
      rw [Log.cell,Log.cell,g _ (by unfold r address;omega),
        g _ (by unfold r address;omega),g _ (by unfold r address;omega)]
    rw [Nat.zero_add,f,h.word _ l]
  intro j l
  have u (k : Nat) (v : k<3) :
      b.read (address o (xs.length+j)+k)=(symbol q j).testBit k := by
    have z : 3*j+k<size q := by unfold size;omega
    rw [show address o (xs.length+j)+k=r+(3*j+k) by unfold r address;omega,
      e _ (by unfold r;omega),(response h.good r q).2 _ z,target,
      show (3*j+k)/3=j by omega,show (3*j+k)%3=k by omega]
  let y := address o (xs.length+j)
  change Log.triple (b.read (y+0)) (b.read (y+1)) (b.read (y+2))=_
  unfold y
  rw [u _ (by decide),u _ (by decide),u _ (by decide)]
  exact Log.decode _ (by unfold symbol;split <;> decide)

theorem marker {w : Word} (q : Label m)
    (f : ∀ j<slots q, w (i+j)=symbol q j) :
    w i=6 ∧ label m w i=q := by
  have g (j : Nat) (h : j≤q.val) : w (i+j)=6 := by
    rw [f _ (by unfold slots;omega),symbol,if_pos h]
  refine ⟨g 0 (Nat.zero_le _),?_⟩
  apply Fin.ext
  let b (j : Nat) := decide (w (i+(j+1))≠6)
  let n := Odometer.first b m
  change n=q.val
  obtain ⟨l,u,z⟩ := Odometer.first_spec b m
  change n≤m at l
  by_cases h : n<q.val
  · have e : n=m := z (by
      change b n=false
      simp only [b,g _ (by omega : n+1≤q.val),ne_eq,not_true,decide_false])
    omega
  by_cases h : q.val<n
  · have e : b q.val=false := u _ h
    have t : w (i+(q.val+1))=7 := by
      rw [f _ (by rw [slots,if_pos (by omega)];omega),symbol,if_neg (by omega)]
    simp [b,t] at e
  omega

end Rule30.Two.Six.Rail.Early
