import Rule30.ClockSelectorProgram

/-!
The next waiting ray distinguishes arrivals 68 ticks apart. It
selects whether the bit just written by the clock selector can
control a second physical write.
-/
namespace Rule30.ClockSelector
open Ruler (frame)

def quarter (c : Bool) (t : Nat) := (if c then 0xd2 else 0xb4 : Nat).testBit (t%8)

theorem quarter_bit (c : Bool) (t : Nat) :
    (quarter c t ^^ ((c ^^ half t) || odd t)) = quarter c (t+1) ∧
    quarter c (t+68) = (!quarter c t) := by
  have f : ∀ i : Fin 8,
      (quarter c i.val ^^ ((c ^^ half i.val) || odd i.val)) = quarter c (i.val+1) ∧
      quarter c (i.val+68) = (!quarter c i.val) := by cases c <;> decide
  have e := f ⟨t%8,by omega⟩
  dsimp only [quarter,half,odd] at e ⊢
  rw [Nat.mod_mod, show t%8%4=t%4 by omega, show t%8%2=t%2 by omega,
    show (t%8+1)%8=(t+1)%8 by omega, show (t%8+68)%8=(t+68)%8 by omega] at e
  exact e

variable {x : Row} {r : Int} {p T : Nat} {s b a c : Bool}

def enableRay (x : Row) (r : Int) (p T : Nat) (c : Bool) :=
  x (r-395) ^^ quarter c p ^^ quarter c (p+T+307)

theorem guard (h : Loaded x r p a c) (z : Contact x r p T s b)
    (t : Nat) (ht : t ≤ T+307) :
    frame x t (r-395) = (x (r-395) ^^ quarter c p ^^ quarter c (p+t)) := by
  induction t with
  | zero => simp [Ruler.origin,Bool.xor_assoc]
  | succ t ih =>
    have ph := before h z t (by omega)
    rw [HiddenTile.advance,localRule, show r-395+1=r-394 by omega,
        show r-395+2=r-393 by omega, ph.1,ph.2,ih (by omega),
        Bool.xor_assoc (_ ^^ _), (quarter_bit c (p+t)).1,Nat.add_assoc]

theorem compare (x : Row) (r : Int) (p T : Nat) (c : Bool) :
    enableRay x r p (T+68) c = (!enableRay x r p T c) := by
  unfold enableRay
  rw [show p+(T+68)+307=p+T+307+68 by omega,(quarter_bit c _).2]
  simp

theorem next_write (h : Loaded x r p a c) (z : Contact x r p T s b) :
    let u := frame x (T+307) (r-396)
    let y := c ^^ (if s then a else b)
    frame x (T+308) (r-396) = (u ^^ (enableRay x r p T c || y)) := by
  dsimp only
  rw [show T+308=T+307+1 by omega,HiddenTile.advance,localRule,
      show r-396+1=r-395 by omega, show r-396+2=r-394 by omega, write h z,
      guard h z _ (Nat.le_refl _),enableRay,Nat.add_assoc p T]


open ForwardLoom.Weave (program duration width offset)

def tests (k d : Bool) : ForwardLoom.Weave.Script := [some k,some k,some d]

/-- Two equal tests and one independent test produce a literal example.
The control v chooses between implication (k implies d) and OR (k or a). -/
theorem two_gates {v : Bool} {j : Int} (h : x (j+957)=v) (k d a : Bool) :
    let w := tests k d
    let y := board x j w a false
    let t := duration (program w) v + 307
    let r := j-↑(width (program w))
    frame y t (r-394) = (if v then a else d) ∧
    frame y t (r-395) = (if v then k else !(k ^^ d)) ∧
    frame y (t+1) (r-396) =
      (frame y t (r-396) ^^ (if v then k || a else !k || d)) := by
  let r := j-↑(width (program (tests k d)))
  let y := board x j (tests k d) a false
  let T := duration (program (tests k d)) v
  have H : Loaded y r (17+offset (program (tests k d))) a false := laid ..
  have z := runs h (tests k d) a false
  have blank : y (r-395)=false := by
    unfold y board lay
    dsimp only [r]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ForwardLoom.Weave.blank _ _ _ (by omega)
  have prev := guard H z (T+307) (Nat.le_refl _)
  rw [blank] at prev
  dsimp only
  rw [write H z,prev,next_write H z]
  unfold enableRay
  rw [blank]
  unfold T
  refine ⟨?_,?_,?_⟩ <;> cases v <;> cases k <;> cases d <;> cases a <;> rfl

end Rule30.ClockSelector
