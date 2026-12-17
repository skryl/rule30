import Rule30.PentaTollSwiftWakeThirdMatch

/-!
All 20 phases, including overlaps across each of the 166 seams
and through the finite initial patch, give one marker occurrence.
This certificate is independent of the free high phase.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 100000

structure View where
  a : Nat
  b : Nat
  m : Nat

def next (w : View) : View := ⟨(w.a|||w.b) ^^^ rot w.b,w.a,sense w.a w.m⟩
def origin : View := ⟨high,low,0⟩

def visit (w : View) : Nat → View
  | 0 => w
  | d+1 => next (visit w d)

def state := visit origin

def expected (d : Nat) := if d=5120 then 128 else 0

def scan (w : View) : Nat → Bool
  | 0 => true
  | d+1 => if (next w).m >>> 73480=expected d then scan (next w) d else false

theorem scanned : scan origin 5180=true := by decide +kernel

theorem later (w : View) (d : Nat) : visit w (d+1)=visit (next w) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [visit,ih]; rfl

theorem readout (w : View) (n d : Nat) (g : scan w n=true) (l : d<n) :
    (visit w (d+1)).m >>> 73480=if n=d+5121 then 128 else 0 := by
  induction n generalizing w d with
  | zero => omega
  | succ n ih =>
    rw [scan] at g
    split at g
    next h =>
      cases d with
      | zero =>
        simp only [show n+1=0+5121 ↔ n=5120 by omega]
        exact h
      | succ d =>
        rw [later,ih _ d g (by omega)]
        simp only [show n+1=d+1+5121 ↔ n=d+5121 by omega]
    next => contradiction

theorem sample {d i : Nat} (h : d<5180) :
    (state (d+1)).m.testBit (3340*22+i)=true ↔ d=59 ∧ i=7 := by
  have g := readout origin 5180 d scanned h
  rw [state,show 3340*22=73480 by decide,←Nat.testBit_shiftRight,g]
  by_cases e : d=59
  · subst d
    rw [if_pos (by decide),show 128=2^7 by decide,Nat.testBit_two_pow]
    simp [eq_comm]
  rw [if_neg (by omega)]
  simp [e]

private theorem off {a i : Nat} (p : a<width) (l : 3340≤i) : a.testBit i=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) l))

private theorem size (a b : Nat) (u : a<width) (v : b<width) :
    (a|||b) ^^^ rot b<width := by
  apply Nat.lt_pow_two_of_testBit
  intro i l
  have s : ((b &&& mask) <<< 19).testBit i=false := by
    have g := off (show mask <<< 19<width by decide +kernel) l
    rw [Nat.testBit_shiftLeft] at g ⊢
    rw [Nat.testBit_and]
    cases h : decide (19≤i) <;> simp [h] at g ⊢
    exact fun _ => g
  rw [Nat.testBit_xor,Nat.testBit_or,off u l,off v l,rot,Nat.testBit_or,s,
    Nat.testBit_and,off (show mask*524287<width by decide +kernel) l]
  simp

theorem bounded (d : Nat) : (state d).a<width ∧ (state d).b<width := by
  induction d with
  | zero => decide +kernel
  | succ d ih => exact ⟨size _ _ ih.1 ih.2,ih.1⟩

def Part (i r h : Nat) := ∀ u,u≤h → (state (r+u)).a.testBit i=want u

theorem stageAt {i : Nat} (l : i<3340) (r h : Nat) (p : h<23) :
    (state (r+h+1)).m.testBit (3340*h+i)=true ↔ Part i r h := by
  induction h with
  | zero =>
    change (sense (state (r+0)).a (state (r+0)).m).testBit _=true ↔ _
    rw [stage _ l (bounded _).1 p]
    simp [Part]
  | succ h ih =>
    change (sense (state (r+(h+1))).a (state (r+(h+1))).m).testBit _=true ↔ _
    rw [stage _ l (bounded _).1 p,show r+(h+1)=r+h+1 by omega,
      Nat.add_sub_cancel,ih (by omega)]
    simp only [Nat.succ_ne_zero,false_or]
    constructor
    · rintro ⟨a,b⟩ u v
      by_cases e : u=h+1
      · subst u;exact b
      exact a _ (by omega)
    intro g
    exact ⟨fun u v => g u (by omega),g (h+1) (by omega)⟩

theorem find {r i : Nat} (l : i<3340) (p : r<5158) :
    Part i r 22 ↔ r=37 ∧ i=7 := by
  rw [←stageAt l _ _ (by decide),sample (by omega)]
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
