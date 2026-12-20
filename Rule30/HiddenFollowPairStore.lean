import Rule30.HiddenFollowPairLaunch
import Rule30.HiddenFollowPairData
import Rule30.HiddenFollowPairQuery

/-!
Two independent input streams arrive as disjoint masks in slots
east of ray 16. A third independent tape occupies the west.
Every jointly high slot can launch at once, but only the nearest
one determines the first crossing of the western tape.
-/
namespace Rule30.HiddenFollow.Pair
open HiddenTile
open Ruler (frame)

abbrev Bits := Nat → Bool
def home (k : Nat) : Int := 16+390*↑k
def mark (k : Nat) := 153+340*k
def address (k : Nat) := 16+34*k
def date (k : Nat) := mark k+68*address k
def stamp (k : Nat) := date k+50

def load (f g w : Bits) : Row := fun i =>
  if i<16 then braid (Relay.tags w) 0 (i-16)
  else
    let k := (i-16).toNat/390
    (cell (f k) (g k)).testBit ((i-16)%390).toNat

def Initial (f g : Bits) (k : Nat) :=
  (f k && g k)=true ∧ ∀i,i<k → (f i && g i)=false

def Installed (x : Row) (f g w : Bits) :=
  Relay.Cold x 16 w 0 ∧ ∀k,Strip x (home k) 390 (cell (f k) (g k))

variable {x : Row} {f g w : Bits} {k i t : Nat} {a b : Bool}

theorem installed (f g w : Bits) : Installed (load f g w) f g w := by
  refine ⟨fun i l => if_pos l,fun n r l => ?_⟩
  rw [load,if_neg (by unfold home;omega)]
  dsimp only
  rw [show (home n+↑r-16).toNat/390=n by unfold home;omega,
    show ((home n+↑r-16)%390).toNat=r by unfold home;omega]

theorem separate (a b : Bool) (i : Nat) :
    (cell a b).testBit i=(((cell false false).testBit i ^^
      (a && dataMask.testBit i)) ^^ (b && queryMask.testBit i)) := by
  have l : dataMask<2^234 ∧ queryMask<2^234 := by decide +kernel
  rw [cell,cell,Nat.testBit_two_pow_mul_add _ (bound a b),
      Nat.testBit_two_pow_mul_add _ (bound false false)]
  by_cases h : i<234
  · cases a <;> cases b <;> simp [pattern,h,Nat.testBit_xor]
  simp [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l.1
      (Nat.pow_le_pow_right (by decide) (by omega : 234≤i))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l.2
      (Nat.pow_le_pow_right (by decide) (by omega : 234≤i)))]

theorem pins (i : Nat) : ¬(dataMask.testBit i && queryMask.testBit i)=true := by
  have e := congrArg (fun n : Nat => n.testBit i) disjoint
  simpa only [Nat.testBit_and,Nat.zero_testBit,Bool.not_eq_true] using e

theorem passive (l : (a && b)=false) : Pass 390 (cell a b) 340 := by
  apply full l
  cases a <;> cases b
  · exact Data.good.passes
  · exact Query.good.passes
  · exact alternate
  contradiction

theorem stride (k : Nat) : home (k+1)=home k+↑(390:Nat) := by unfold home;omega

theorem through (h : Installed x f g w) (s : ∀i,i<k → (f i && g i)=false)
    (v : Wave x (home k) t) : Wave x 16 (t+340*k) := by
  induction k generalizing t with
  | zero => exact v
  | succ k ih =>
    rw [stride] at v
    have z := (passive (s k (by omega))).relay (h.2 k) v
    have u := ih (fun i l => s i (by omega)) z
    rwa [show t+340+340*k=t+340*(k+1) by omega] at u

theorem Installed.arrival (h : Installed x f g w) (q : Initial f g k) :
    Wave x 16 (mark k) := by
  have r := h.2 k
  obtain ⟨e,l⟩ := Bool.and_eq_true_iff.mp q.1
  rw [e,l] at r
  exact through h q.2 (launch r)

theorem Installed.idle (h : Installed x f g w) (q : ∀k,(f k && g k)=false)
    (t k : Nat) : Strip (frame x t) (home k) 390 (layer 390 (cell (f k) (g k)) t) := by
  induction t generalizing k with
  | zero => rw [Ruler.origin];exact h.2 _
  | succ t ih =>
    have z := (ih (k+1)).trim (m:=2) (by decide)
      ((passive (q (k+1))).1.parts t).2
    rw [stride] at z
    exact (passive (q k)).1.step (ih k) z

theorem Installed.quiet (h : Installed x f g w) (q : ∀k,(f k && g k)=false)
    (t : Nat) : Quiet x 16 t :=
  fun r _ => (h.idle q r 0).trim (by decide) ((passive (q 0)).1.parts r).2

theorem exterior (f g w : Bits) (m n : Nat)
    (p : ∀i,m≤i → w i=false) (q : ∀i,n≤i → f i=false ∧ g i=false) :
    (∀ i : Int,i<(16:Int)-78*↑m → load f g w i=lane false 0 (i-16)) ∧
    ∀ i,home n≤i → load f g w i=(cell false false).testBit ((i-16)%390).toNat := by
  constructor
  · intro i l
    rw [load,if_pos (by omega),braid,Relay.tags,p _ (by omega),ite_self]
  intro i l
  have r := q ((i-16).toNat/390) (by unfold home at l;omega)
  rw [load,if_neg (by unfold home at l;omega)]
  dsimp only
  rw [r.1,r.2]

end Rule30.HiddenFollow.Pair
