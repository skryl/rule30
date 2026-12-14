import Rule30.TransitPostAddress
import Rule30.TransitLinkPulse

/-!
A moving three-cell detector on arbitrary memory. At each crossing
before the first nonzero pair, two outputs equal the incoming bit
and one is its complement. At first contact the third cell is still
the complement, and one or both of the others match it. Thus a
fixed pattern test detects the end of a run of zeros of unknown
length. The output pair performs a controlled binary subtraction.
-/
namespace Rule30.Transit.Post.Signal
open Ruler (frame)

structure Code (x : Row) (b : Bool) : Prop where
  first : x 15=b
  together : (x 15 || x 16)=b
  high : (x 16 || x 17)=true

def low (u : Nat) : Int := 13-2*u
def top (u : Nat) : Int := 14-2*u

def Clear (x : Row) (u : Nat) :=
  ∀ j : Int, 15-2*u≤j → j<15 → x j=false

def scan (x : Row) (u : Nat) (j : Int) := frame x (u+1) (j-2*↑(u+1:Nat))

def alarm (x : Row) (u : Nat) :=
  (scan x u 15 == scan x u 17) || (scan x u 16 == scan x u 17)

def odd (u : Nat) := decide (u%2=1)

/-- The parity sign compensates for the updates of the upper
input while it is waiting for the lower one to be read. -/
def upper (x : Row) (u : Nat) :=
  x (low u) ^^ (odd (u+1) && x (top u))

variable {x : Row} {b : Bool} {u v : Nat}

theorem Clear.short (c : Clear x u) (le : v≤u) : Clear x v :=
  fun _ l h => c _ (by omega) h

theorem Clear.quiet (c : Clear x u) : Link.Quiet x (top u) u :=
  fun _ l h => c _ (by unfold top at l;omega) (by unfold top at h;omega)

theorem Clear.near (c : Clear x u) (v : Nat) (le : v≤u) :
    frame x v (low u)=(x (low u) ^^ (odd v && x (top u))) := by
  induction v with
  | zero => rw [Ruler.origin];simp [odd]
  | succ v ih =>
    have same : frame x v (low u+2)=false := by
      have q : Link.Quiet x (low u+2) v :=
        fun _ l h => c _ (by unfold low at l;omega) (by unfold low at h;omega)
      rw [q.hold (Nat.le_refl _),c _ (by unfold low;omega) (by unfold low;omega)]
    have h : odd (v+1)= !odd v := by
      unfold odd
      by_cases e : v%2=1
      · simp [e,show ¬(v+1)%2=1 by omega]
      simp [e,show (v+1)%2=1 by omega]
    rw [West.tick,show low u+1=top u by unfold low top;omega,
      c.quiet.hold (by omega),same,ih (by omega),h]
    exact (show ∀ a b t : Bool,
      localRule (a ^^ (t && b)) b false=(a ^^ ((!t) && b)) by decide) _ _ _

theorem Code.arrive (h : Code x b) (c : Clear x u) :
    frame x u (15-2*u)=b ∧
    (frame x u (15-2*u) || frame x u (16-2*u))=b ∧
    (frame x u (16-2*u) || frame x u (17-2*u))=true := by
  induction u with
  | zero =>
    simp only [Ruler.origin,Int.ofNat_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨h.first,h.together,h.high⟩
  | succ u ih =>
    obtain ⟨d,g,r⟩ := ih (c.short (by omega))
    have z (j : Int) (l : 13-2*u≤j) (m : j≤14-2*u) : frame x u j=false := by
      have q : Link.Quiet x j u := fun _ a l => c _ (by omega) (by omega)
      rw [q.hold (Nat.le_refl _),c _ (by omega) (by omega)]
    rw [West.tick,West.tick,West.tick,
      show (15:Int)-2*↑(u+1:Nat)=13-2*u by omega,
      show (16:Int)-2*↑(u+1:Nat)=14-2*u by omega,
      show (17:Int)-2*↑(u+1:Nat)=15-2*u by omega,
      show (13:Int)-2*u+1=14-2*u by omega,
      show (13:Int)-2*u+2=15-2*u by omega,
      show (14:Int)-2*u+1=15-2*u by omega,
      show (14:Int)-2*u+2=16-2*u by omega,
      show (15:Int)-2*u+1=16-2*u by omega,
      show (15:Int)-2*u+2=17-2*u by omega,z _ (by omega) (by omega),z _ (by omega) (by omega)]
    simp only [localRule,g,r]; rw [d]
    cases b <;> decide

theorem Code.subtract (h : Code x b) (c : Clear x u) :
    scan x u 16=(x (top u) ^^ b) ∧
      scan x u 15=(upper x u ^^ (b && !x (top u))) ∧ scan x u 17= !b := by
  obtain ⟨d,g,r⟩ := h.arrive c
  have p : odd (u+1)= !odd u := by
    unfold odd
    by_cases e : u%2=1
    · simp [e,show ¬(u+1)%2=1 by omega]
    simp [e,show (u+1)%2=1 by omega]
  unfold scan
  rw [West.tick,West.tick,West.tick,
    show (15:Int)-2*↑(u+1:Nat)=low u by unfold low;omega,
    show (16:Int)-2*↑(u+1:Nat)=top u by unfold top;omega,
    show (17:Int)-2*↑(u+1:Nat)=15-2*u by omega,
    show low u+1=top u by unfold low top;omega,show low u+2=15-2*u by unfold low;omega,
    show top u+1=15-2*u by unfold top;omega,show top u+2=16-2*u by unfold top;omega,
    show (15:Int)-2*u+1=16-2*u by omega,show (15:Int)-2*u+2=17-2*u by omega,
    c.quiet.hold (Nat.le_refl _),c.near u (Nat.le_refl _),upper,p]
  simp only [localRule,g,r]; rw [d]
  cases x (top u) <;> cases x (low u) <;> cases b <;> cases odd u <;> decide

theorem Code.detect (h : Code x b) (c : Clear x u) :
    alarm x u=(x (top u) || x (low u)) ∧
    (scan x u 16 == scan x u 17)=x (top u) := by
  obtain ⟨a,d,r⟩ := h.subtract c
  rw [alarm,a,d,r,upper]
  cases x (top u) <;> cases x (low u) <;> cases b <;> cases odd (u+1) <;> decide

theorem Code.silent (h : Code x b) (c : Clear x u) (lt : v<u) : alarm x v=false := by
  rw [(h.detect (c.short (by omega))).1,c _ (by unfold top;omega) (by unfold top;omega),
    c _ (by unfold low;omega) (by unfold low;omega)]
  rfl

theorem Code.no_hit (h : Code x b) :
    (∀ v, alarm x v=false) ↔ ∀ j : Int, j<15 → x j=false := by
  constructor
  · intro a
    have g (u : Nat) : Clear x u := by
      induction u with
      | zero => intro j lo hi;omega
      | succ u ih =>
        have z := (h.detect ih).1.symm.trans (a u)
        rw [Bool.or_eq_false_iff] at z
        intro j lo hi
        rcases show j=top u ∨ j=low u ∨ 15-2*u≤j by unfold top low;omega with e|e|e
        · rw [e,z.1]
        · rw [e,z.2]
        exact ih _ e hi
    exact fun j lo => g (15-j).toNat _ (by omega) lo
  intro e u
  exact h.silent (u:=u+1) (fun _ _ l => e _ l) (by omega)

end Rule30.Transit.Post.Signal
