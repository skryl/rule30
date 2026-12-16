import Rule30.MovingLinkAngle

/-! Geometry of a hypothetical support line. A row is characterized
only through its two western guard bits. Progress of the guard may be
zero or one cell in each tick. -/
namespace Rule30.MovingLink.Angle
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal (bit same)
open Center.Reverse (word)

def crest (i : Nat) := (41*i+52)/53
def gap (i : Nat) := crest (i+1) - crest i
def length (i : Nat) := gap i + 1
def later (i : Nat) := (i+1)%53
def earlier (i : Nat) := (i+52)%53
def place (p i : Nat) : Int := ↑p + ↑(crest i) - 41*↑i
def low (p i : Nat) : Nat := (bit (place p i-1)).toNat + 2*(bit (place p i)).toNat
def high (p i : Nat) : Nat :=
  (bit (place p i-41)).toNat + 2*gap i*(bit (place p i-40)).toNat

def pos (d : Int) (S t : Nat) := d+(41*((t:Int)-S)+52)/53
def slot (S t : Nat) := (((t:Int)-S)%53).toNat

theorem progress (i : Nat) : gap i≤1 := by unfold gap crest; omega

private theorem position (d : Int) (S t k : Nat) :
    pos d S (t+k) = d + ↑(crest (slot S t+k)) + 41*(((t:Int)-S)/53) := by
  let q := ((t:Int)-S)/53
  unfold pos
  have e : 41*((↑(t+k:Nat):Int)-S)+52 =
      41*↑(slot S t+k:Nat)+52 + 41*q*53 := by
    unfold slot q
    omega
  have f : (41*↑(slot S t+k:Nat)+52:Int)/53 = ↑(crest (slot S t+k)) := by
    unfold crest
    omega
  rw [e,Int.add_mul_ediv_right _ _ (by decide),f]
  omega

theorem pos_next (d : Int) (S t : Nat) :
    pos d S (t+1)=pos d S t + ↑(gap (slot S t)) := by
  have f := position d S t 0
  simp only [Nat.add_zero] at f
  rw [position d S t 1,f]
  unfold gap crest
  omega

theorem slot_next (S t : Nat) : slot S (t+1)=later (slot S t) := by
  unfold slot later
  omega

theorem slot_prev (S t : Nat) : slot S t=earlier (slot S (t+1)) := by
  unfold slot earlier
  omega

def Span (x : Row) (d : Int) (S A B p : Nat) :=
  ∀ t, A≤t → t+1≤B →
    word (run x t) (pos d S t-1) 2 = low p (slot S t) ∧
    word (run x (t+1)) (pos d S t) (length (slot S t)) = high p (slot S t)

/-- No finite word at this offset in the specified time class, provided
the strip covers the indicated margins of past and future rows. -/
def Bad (p i w u v z : Nat) :=
  ∀ (x : Row) (d : Int) (S A B t : Nat), Span x d S A B p →
    A+u≤t → t+v≤B → slot S t=i →
    word (run x t) (pos d S t+1) w ≠ z

def ref (a d : Int) (S : Nat) := ((a+d-41*↑S)%533).toNat

theorem line {x : Row} {d a : Int} {S A B : Nat}
    (h : ∀ t j, A≤t → t≤B → rank t j<rank S (d+1) → ¬Wrong x a t j) :
    Span x d S A B (ref a d S) := by
  have e (t : Nat) (j : Int) (l : A≤t) (r : t≤B) (k : j≤pos d S t) :
      run x t j=bit (a+j-41*↑t) := by
    apply Classical.byContradiction
    exact h t j l r (by unfold rank; unfold pos at k; omega)
  intro t l r
  have g : (a+pos d S t-41*↑t)%533=(place (ref a d S) (slot S t))%533 := by
    have f := position d S t 0
    simp only [Nat.add_zero] at f
    suffices q : a+pos d S t-41*↑t = place (ref a d S) (slot S t) +
        533*((a+d-41*↑S)/533-4*(((t:Int)-S)/53)) by
      rw [q,Int.add_mul_emod_self_left]
    unfold place ref
    unfold slot at *
    omega
  have g' (m n : Int) (r : m-n=a+pos d S t-41*↑t-place (ref a d S) (slot S t)) :
      bit m=bit n := by
    apply same
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,r,←Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact g
  constructor
  · simp only [word,Int.sub_add_cancel,Nat.mul_zero,Nat.add_zero,low]
    rw [e t _ l (by omega) (by omega),e t _ l (by omega) (by omega)]
    rw [g' _ (place (ref a d S) (slot S t)-1) (by omega),
        g' (a+pos d S t-41*↑t) (place (ref a d S) (slot S t)) (by omega)]
  have k := pos_next d S t
  have f := e (t+1) (pos d S t) (by omega) r (by omega)
  rw [g' _ (place (ref a d S) (slot S t)-41) (by omega)] at f
  have c := progress (slot S t)
  rcases (show gap (slot S t)=0 ∨ gap (slot S t)=1 by omega) with u | u
  · simp [length,high,u,word,f]
  have y := e (t+1) (pos d S t+1) (by omega) r (by omega)
  rw [g' _ (place (ref a d S) (slot S t)-40) (by omega)] at y
  simp [length,high,u,word,f,y]

def Excluded (p : Nat) := Bad p 0 1 263 128 (!bit (↑p+1)).toNat

theorem tested (h : ∀ p:Fin 533, Excluded p.val) : Drop := by
  intro x a t i l w
  apply Classical.byContradiction
  intro r
  let d := i-1
  let p := ref a d t
  have cover : Span x d t (t-263) (t+128) p := by
    apply line
    intro u j b c f q
    exact r ⟨u,j,by omega,c,q,by unfold d at f;simpa using f⟩
  apply h ⟨p, by unfold p ref;omega⟩ x d t (t-263) (t+128) t cover
    (by omega) (by omega) (by simp [slot])
  have g : run x t i=(!bit (↑p+1)) := by
    have q : bit (↑p+1)=bit (a+i-41*↑t) := same (by unfold p ref d;omega)
    rw [q]
    exact (show ∀ b c : Bool, b≠c → b=(!c) by decide) _ _ w
  have e : pos d t t+1=i := by unfold pos d;omega
  change word (run x t) (pos d t t+1) 1=(!bit (↑p+1)).toNat
  simp [word,e,g]

end Rule30.MovingLink.Angle
