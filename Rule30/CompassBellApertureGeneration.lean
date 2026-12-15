import Rule30.CompassBellApertureHalve

/-!
Load two unary counts and two literal bits. No input position can
mark. The two generated counts share h low zero digits, so even
the earliest possible mark needs h more complete regenerations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits

def value (m : Nat) (p : Bool) := 2*m+p.toNat
def issue (b : Bool) := data false++data b

def portion (h m : Nat) (p : Bool) :=
  copies (issue true) (2^h*(2*m))++copies (issue p) (2^h)

def half (h m : Nat) (p : Bool) (s : Bits) := portion h m p++(data false++s)

def tape (h m n : Nat) (p q : Bool) := half h m p gap++half h n q stop
def source (h m n : Nat) (p q : Bool) := start (tape h m n p q)
def turns (h m n : Nat) := 6*(2^h*(2*(m+n)+2)+2)

private theorem side (h m : Nat) (p : Bool) :
    Reads 0 (portion h m p) 0 (units (2^h*value m p)) := by
  have c (b : Bool) : Reads 0 (issue b) 0 (if b then unit else []) :=
    (first false).join (other b)
  have y := (each (c true) (2^h*(2*m))).join (each (c p) (2^h))
  rw [value,Nat.mul_add,units,combine]
  cases p
  · rw [Bool.toNat_false,Nat.mul_zero]
    have eq (j : Nat) : copies [] j=[] := by
      induction j with
      | zero => rfl
      | succ k ih => rw [copies,ih];rfl
    simpa only [if_pos rfl,if_neg (by decide : ¬false=true),eq,copies,portion] using y
  rw [Bool.toNat_true,Nat.mul_one]
  exact y

theorem amount (h m n : Nat) (p q : Bool) :
    (tape h m n p q).length=turns h m n := by
  have t (b : Bool) : (issue b).length=6 := rfl
  simp only [tape,half,portion,List.length_append,size,t,
    show (data false).length=3 from rfl,show gap.length=3 from rfl,
    show stop.length=3 from rfl,turns,Nat.mul_add]
  omega

theorem load (h m n : Nat) (p q : Bool) :
    Clear (source h m n p q) (turns h m n)
      (round (2^h*value m p) (2^h*value n q)) := by
  have a := (side h m p).join ((first false).join sepRight)
  have b := (side h n q).join ((first false).join finish)
  have c := (a.join b).whole
  rw [←amount h m n p q]
  simpa only [source,tape,half,round,queue,front,List.nil_append,List.append_assoc] using c

theorem initial_clear (h m n : Nat) (p q : Bool) (i : Nat)
    (a : i<(tape h m n p q).length) : ¬Mark (At (source h m n p q) i) :=
  (load h m n p q).quiet (by rw [←amount h m n p q];exact a)

def delay : Nat → Nat → Nat
  | 0,_ => 0
  | h+1,u => 3*(2^(h+1)*u+2)+delay h u

theorem peel (h m n : Nat) :
    Clear (round (2^h*m) (2^h*n)) (delay h (m+n)) (round m n) := by
  induction h with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,delay]
    exact .done _
  | succ h ih =>
    have power (u : Nat) : 2^(h+1)*u=2*(2^h*u) := by rw [Nat.pow_succ',Nat.mul_assoc]
    rw [delay,Nat.mul_add _ m n]
    have a := same (2^(h+1)*m) (2^(h+1)*n) (by rw [power,power];omega)
    have cuts (u : Nat) : 2^(h+1)*u/2=2^h*u := by rw [power];omega
    rw [cuts,cuts] at a
    exact a.add ih

def elapsed (h m n : Nat) (p q : Bool) := turns h m n+delay h (value m p+value n q)

theorem fresh (h m n : Nat) (p q : Bool) :
    Clear (source h m n p q) (elapsed h m n p q) (round (value m p) (value n q)) :=
  (load h m n p q).add (peel _ _ _)

theorem verdict (h m n : Nat) (p q : Bool) :
    Reaches (source h m n p q) ↔ m≠n ∨ p≠q := by
  rw [(fresh h m n p q).continue,compare,value,value]
  cases p <;> cases q <;> simp <;> omega

theorem again (h m n : Nat) (p : Bool) :
    Clear (source h m n p p) (elapsed h m n p p+span (value m p) (value n p))
      (round m n) := by
  have e := same (value m p) (value n p) (by unfold value;omega)
  have c (j : Nat) : value j p/2=j := by cases p <;> simp [value] <;> omega
  rw [c,c] at e
  exact (fresh _ _ _ _ _).add e

def launch (h m n : Nat) := turns h m n+delay h (2*(m+n)+1)+(3*(2*(m+n)+3)-1)

theorem divergent (h m n : Nat) {p q : Bool} (b : p≠q) :
    FirstMark (source h m n p q) (launch h m n) := by
  have a : value m p+value n q=2*(m+n)+1 := by
    cases p <;> cases q <;> simp_all [value] <;> omega
  have v := different (value m p) (value n q) (by
    cases p <;> cases q <;> simp_all [value] <;> omega)
  have e := (fresh h m n p q).transfer v
  rw [elapsed,span,a,show 2*(m+n)+1+2=2*(m+n)+3 by omega] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits
