import Rule30.CompassEdge
import Rule30.Cascade
import Rule30.PulseSupply

/-!
A delayed controlled flip on literal neighbouring cells.

The carrier reaches the gate at its very last tick. Before then a
comparison with an unperturbed periodic right half-line controls every
moving ray on the left, including any prescribed strip of raw memory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon
open Ruler

def bed (t : Nat) (j : Int) := bit (1+j+11*t)

theorem bed.next (t : Nat) (j : Int) :
    bed (t+1) j=(bed t j ^^ (bed t (j+1) || bed t (j+2))) := by
  have e (u : Nat) (i : Int) : bed u i=stock u (i-94) := by
    unfold bed stock
    congr 1
    omega
  rw [e,e,e,e,stock.next,show j+1-94=j-94+1 by omega,
    show j+2-94=j-94+2 by omega]

theorem bed.row (t : Nat) : frame (bed 0) t=bed t := by
  induction t with
  | zero => exact origin _
  | succ t ih =>
    rw [add,ih]
    funext j
    exact (Rotor.tick _ _).trans (next _ _).symm

def shadow (x : Row) : Row := fun j => if j<2 then x j else bed 0 j

variable {x y : Row} {t m n : Nat} {b : Bool}

theorem shadow.high (x : Row) (t : Nat) (j : Int) (lo : 2≤j) :
    frame (shadow x) t j=bed t j := by
  rw [← bed.row t]
  exact same (a:=2) (fun k hk => if_neg (by omega)) t j lo

theorem shadow.low (x : Row) (j : Int) (le : j≤1) : shadow x j=x j :=
  if_pos (by omega)

theorem shadow.side (x : Row) (t : Nat) :
    (frame (shadow x) t 1 ^^ bed t 1)=(x 1 ^^ true) := by
  have e := Pulse.unique (j:=1) (x:=shadow x) (y:=bed 0)
    (fun k hk => if_neg (by omega)) t
  rw [bed.row,shadow.low _ _ (by decide)] at e
  exact e

theorem shadow.restore (x : Row) (m n : Nat) (j : Int) (lo : -(n:Int)≤j) :
    frame (shadow x) (101*m*2^(n+1)) j=shadow x j := by
  have r (i : Int) : bed (101*m) i=bed 0 i := by
    apply bit.same
    omega
  have top (i : Int) (l : 1≤i) : frame (shadow x) (101*m) i=shadow x i := by
    by_cases h : i=1
    · subst i
      have w := side x (101*m)
      rw [r,show bed 0 1=true by decide,Bool.xor_left_inj] at w
      rw [low _ _ (by decide),w]
    rw [high _ _ _ (by omega),r,shadow,if_neg (by omega)]
  have tail (i : Int) (hi : i<0) :
      Cascade.frame (shadow x) 0 (0+101*m) i=Cascade.frame (shadow x) 0 0 i := by
    have h := top (-i) (by omega)
    simpa [Cascade.frame,frame,run,Int.sub_eq_add_neg,Int.add_comm] using h
  have e := Cascade.repeat_from_tail (shadow x) 0 0 (101*m) tail (n+1) 0 (-j) (by omega)
  simpa [Cascade.frame,frame,run,Int.sub_eq_add_neg,Int.add_comm] using e

/-- The two traces on the right of the target before the gate fires.
Only the last update uses the signal. -/
structure Signal (y : Row) (t : Nat) (b : Bool) : Prop where
  before : ∀ u<t, ∀ j : Int, 1≤j → j≤2 → frame y u j=bed u j
  side : frame y t 1=false
  incoming : frame y t 2=(!b)
  safe : (frame y t 2 || frame y t 3)=true

private theorem Signal.start (h : Signal y t b) (pos : 0<t) : y 1=true := by
  have e := h.before 0 pos 1 (by decide) (by decide)
  rw [origin] at e
  exact e

private theorem Signal.close (h : Signal y t b) (agree : ∀ i≥2, x i=y i)
    (pos : 0<t) (last : (t+1)%101=0) (u : Nat) (le : u≤t) :
    frame x u 1=frame (shadow x) u 1 := by
  have p := Pulse.unique (j:=1) (x:=x) (y:=y) (fun i hi => agree i (by omega)) u
  have atone : frame y u 1=bed u 1 := by
    by_cases l : u<t
    · exact h.before u l _ (by decide) (by decide)
    have z : u=t := by omega
    rw [z,h.side,bed,bit.same (j:=92) (by omega)]
    decide
  rw [atone,h.start pos,← shadow.side x u,Bool.xor_left_inj] at p
  exact p

private theorem Signal.below (h : Signal y t b) (agree : ∀ i≥2, x i=y i)
    (pos : 0<t) (last : (t+1)%101=0) (u : Nat) (le : u≤t)
    (j : Int) (lo : j≤2) (early : j=2 → u<t) :
    frame x u j=frame (shadow x) u j := by
  induction u generalizing j with
  | zero =>
    rw [origin,origin]
    by_cases e : j=2
    · subst j
      have s := h.before 0 pos 2 (by decide) (by decide)
      rw [origin] at s
      rw [agree _ (by decide),s,shadow,if_neg (by decide)]
    exact (shadow.low _ _ (by omega)).symm
  | succ u ih =>
    by_cases e : j=2
    · subst j
      exact (same agree (u+1) 2 (by decide)).trans
        ((h.before _ (early rfl) _ (by decide) (by decide)).trans
          (shadow.high _ _ _ (by decide)).symm)
    by_cases f : j=1
    · subst j
      exact h.close agree pos last _ le
    rw [add,add,Rotor.tick,Rotor.tick,ih (by omega) j (by omega) (by omega),
      ih (by omega) (j+1) (by omega) (by omega),
      ih (by omega) (j+2) (by omega) (by omega)]

/-- The adjacent control and all earlier data down to `-n` survive.
The target is XORed with the AND of the control and the incoming bit. -/
structure Outcome (x : Row) (s n : Nat) (b : Bool) : Prop where
  target : frame x s 0=(x 0 ^^ (x 1 && b))
  control : frame x s 1=x 1
  memory : ∀ j : Int, -(n:Int)≤j → j<0 → frame x s j=x j

theorem Signal.fire (h : Signal y t b) (agree : ∀ i≥2, x i=y i)
    (pos : 0<t) (sync : t+1=101*m*2^(n+1)) : Outcome x (t+1) n b := by
  have last : (t+1)%101=0 := by rw [sync,Nat.mul_assoc];omega
  have r (i : Int) (lo : -(n:Int)≤i) (hi : i≤1) : frame (shadow x) (t+1) i=x i := by
    rw [sync,shadow.restore _ _ _ _ lo,shadow.low _ _ hi]
  have p (j : Int) (le : j≤1) := h.below agree pos last t (Nat.le_refl _) j
    (by omega) (by omega)
  have f : frame x t 1=(!x 1) := by
    have v := Pulse.unique (j:=1) (x:=x) (y:=y)
      (fun i hi => agree i (by omega)) t
    simpa [h.side,h.start pos] using v
  have g := p 1 (by decide)
  have q : frame x t 0=(!x 0) := by
    have e := r 0 (by omega) (by decide)
    rw [add,Rotor.tick,← p 0 (by decide),Int.zero_add,Int.zero_add,← g,f,shadow.high _ _ _ (by decide),
      bed,bit.same (j:=93) (by omega),show bit 93=true by decide] at e
    simp only [Bool.or_true,Bool.xor_true] at e
    exact Bool.not_eq_eq_eq_not.mp e
  refine ⟨?_,?_,?_⟩
  · rw [add,Rotor.tick,q,Int.zero_add,Int.zero_add,f,same agree _ _ (by decide),h.incoming]
    cases x 0 <;> cases x 1 <;> cases b <;> rfl
  · rw [add,Rotor.tick,f,show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,same agree _ _ (by decide),same agree _ _ (by decide),h.safe]
    simp
  intro j lo hi
  rw [← r j lo (by omega),add,add,Rotor.tick,Rotor.tick,
    p j (by omega),p (j+1) (by omega),p (j+2) (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Ribbon
