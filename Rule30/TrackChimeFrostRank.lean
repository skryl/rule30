import Rule30.TrackChimeFrostSeed

/-! Both circuits have the same ordered firing rows. Intervening
idle rays and the elapsed time at each contact can differ. -/
namespace Rule30.TrackChime.Frost
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Divider (origin Wire)
set_option Elab.async false
set_option maxHeartbeats 500000

def pos (c : Clock) (K r : Nat) := c.distance (K+r)-K

theorem positions (c : Clock) (K r : Nat) :
    K+pos c K r=c.distance (K+r) := by
  have f (k : Nat) : k≤c.distance k := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.lt_of_le_of_lt ih (Sieve.strict c (Nat.lt_succ_self k))
  exact Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) (f (K+r)))

theorem strict (c : Clock) (K : Nat) : ∀i j,i<j → pos c K i<pos c K j := by
  intro i j l
  have := Sieve.strict c (Nat.add_lt_add_left l K)
  rw [←positions,←positions] at this
  omega

def At (K : Nat) (a : Nat → Nat) (j n : Nat) :=
  ∃r b,j=a r ∧ n=2^(K+r)*b ∧ b%2=1

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

def old := pos (Sieve.field p w) (origin p w)
def addr := pos (board p w) (origin p w)

omit layout in
theorem split (n : Nat) (g : Slate.start p w n=true) (h : 0<n) :
    ∃r b,n=2^(origin p w+r)*b ∧ b%2=1 := by
  rw [Slate.start,decide_eq_true_eq] at g
  obtain ⟨q,e⟩ := g
  have l : 0<q := by
    by_cases z : q=0
    · simp [z] at e;omega
    omega
  obtain ⟨r,b,t,m⟩ := Sieve.valuation _ l
  exact ⟨r,b,by rw [e,t,Nat.pow_add,Nat.mul_assoc],m⟩

omit layout in
theorem launched (n r b : Nat) (e : n=2^(origin p w+r)*b) :
    Slate.start p w n=true := by
  rw [Slate.start,decide_eq_true_eq,e,Nat.pow_add,Nat.mul_assoc]
  exact ⟨_,rfl⟩

omit layout in
theorem oldAt (j n : Nat) :
    Slate.out p w n j=true ↔ At (origin p w) (old p w) j n := by
  have f (r b : Nat) (e : n=2^(origin p w+r)*b) (g : b%2=1) :
      Slate.out p w n j=true ↔ j=old p w r := by
    rw [Slate.sensing,launched _ _ _ _ _ e,Bool.true_and]
    have h := Sieve.expired (u:=origin p w+j) (Sieve.unit p w) e g
    rw [←positions] at h
    exact h.trans (Nat.add_left_cancel_iff)
  constructor
  · intro g
    have z := Slate.fired p w n j g
    obtain ⟨_,_,_,l⟩ := z
    rw [Slate.sensing,Bool.and_eq_true] at g
    obtain ⟨r,b,e,h⟩ := split _ _ _ g.1 l
    exact ⟨r,b,(f r b e h).mp (by rw [Slate.sensing,Bool.and_eq_true];exact g),e,h⟩
  rintro ⟨r,b,a,e,h⟩
  exact (f r b e h).mpr a

theorem pulse (r b : Nat) (g : b%2=1) :
    Pulse.Signal (row p w) (2^(origin p w+r)*b) (-↑(addr p w r)) true := by
  let c := board p w
  have h := Short.odd c (origin p w+r) b g
  have t : c.tap (origin p w+r)= -↑(addr p w r) := by
    rw [Clock.tap,←positions]
    change (origin p w:Int)-↑(origin p w+addr p w r) = -(addr p w r:Int)
    omega
  rw [t,show c.P=1 from rfl,Nat.one_mul] at h
  exact h

theorem window (n r b : Nat) (e : n=2^(origin p w+r)*b) (g : b%2=1) (j : Nat)
    (l : j≤addr p w r) :
    sample (row p w) n j=decide (j=addr p w r) := by
  have f := pulse p w r b g
  rw [←e] at f
  by_cases t : j=addr p w r
  · rw [t,decide_eq_true rfl];exact direct _ _ _ _ _ f
  rw [decide_eq_false t]
  exact direct _ _ _ _ _ ⟨by rw [Bool.xor_false];exact f.2 _ (by omega),fun i y => f.2 _ (by omega)⟩

def on (n : Nat) : Nat → Bool
  | 0 => Slate.start p w n
  | j+1 => on n j && !sample (row p w) n j

def out (j n : Nat) := on p w n j && sample (row p w) n j

theorem runTo (n r b : Nat) (e : n=2^(origin p w+r)*b) (g : b%2=1) (j : Nat) :
    on p w n j=true ↔ j≤addr p w r := by
  induction j with
  | zero => simp [on,launched p w n r b e]
  | succ j ih =>
    rw [on,Bool.and_eq_true,ih]
    by_cases l : j≤addr p w r
    · rw [window _ _ _ _ _ e g j l,Bool.not_eq_true',decide_eq_false_iff_not];omega
    exact ⟨fun h => (l h.1).elim,fun y => (l (by omega)).elim⟩

theorem fired (j n : Nat) : out p w j n=true ↔ At (origin p w) (addr p w) j n := by
  have f (r b : Nat) (e : n=2^(origin p w+r)*b) (g : b%2=1) :
      out p w j n=true ↔ j=addr p w r := by
    rw [out,Bool.and_eq_true,runTo _ _ _ _ _ e g]
    by_cases l : j≤addr p w r
    · rw [window _ _ _ _ _ e g j l,decide_eq_true_eq];omega
    exact ⟨fun h => (l h.1).elim,fun y => (l (by omega)).elim⟩
  constructor
  · intro g
    have h (a : Nat) (v : on p w n a=true) : Slate.start p w n=true := by
      induction a with
      | zero => exact v
      | succ a ih => exact ih (((Bool.and_eq_true _ _).mp v).1)
    have v := (Bool.and_eq_true _ _).mp g
    have l : 0<n := by
      by_cases z : n=0
      · have r := v.2
        rw [z,sample,Nat.zero_add,((edge p w).after _).2 _ (by omega)] at r
        contradiction
      omega
    obtain ⟨r,b,e,a⟩ := split _ _ _ (h j v.1) l
    exact ⟨r,b,(f _ _ e a).mp g,e,a⟩
  rintro ⟨r,b,a,e,h⟩
  exact (f r b e h).mpr a

end Rule30.TrackChime.Frost
