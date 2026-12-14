import Rule30.Quad.Aggregate

/-!
Four-way polynomial branches. Each state picks a separate integer
polynomial, on arbitrary signed unary inputs. Its square shifts the
arrival by four beats per unit. The launch time, width, decoding key
and inverse continuation are independent of all input signs.
-/
namespace Rule30.Quad.Poly
open Polynomial (Inputs lengths eval)

def core (w : Inputs) (p : Bank) (f : Map) :=
  ((before w p ++ compile f) ++ Test.skew) ++ after w p

def base (n : Nat → Nat) (p : Bank) (f : Map) :=
  2*(full n p).nominal + beats 0 (compile f) + 149 + beats 0 (compile label)

def area (n : Nat → Nat) (p : Bank) (f : Map) :=
  2*(full n p).size + cells (compile f) + cells Test.skew

theorem core_ok (w : Inputs) (p : Bank) (f : Map) (s : Q) :
    finish s (core w p f) = label (f s) ∧
    (beats s (core w p f) : Int) =
      ↑(base (lengths w) p f) + (slot (f s):Int) - 32 + 4 * scores w p s ∧
    cells (core w p f) = area (lengths w) p f := by
  have h := before_ok w p
  have k := after_ok w p
  have a := h.nominal s
  have t := uniform f s
  unfold ticks at t
  have b := (Test.skew_time (f s)).2
  have c := k.nominal (label (f s))
  rw [refund] at c
  obtain ⟨r,z,l⟩ := append (before w p) (compile f) s
  obtain ⟨r',z',l'⟩ := append (before w p ++ compile f) Test.skew s
  obtain ⟨r'',z'',l''⟩ := append ((before w p ++ compile f) ++ Test.skew) (after w p) s
  rw [h.endState,correct] at r
  rw [h.endState] at z
  rw [h.size] at l
  rw [r,(Test.skew_time _).1] at r'
  rw [z,r] at z'
  rw [l] at l'
  rw [r',k.endState] at r''
  rw [z',r'] at z''
  rw [l',k.size] at l''
  rw [core,r'',z'',l'',base,area]
  exact ⟨rfl,by omega,by omega⟩

def turns (n : Nat → Nat) (p : Bank) (f : Map) := base n p f / 32
def pad (n : Nat → Nat) (p : Bank) (f : Map) := nominal (turns n p f) - base n p f
def program (w : Inputs) (p : Bank) (f : Map) :=
  core w p f ++ List.replicate (pad (lengths w) p f) .pad

theorem timing (w : Inputs) (p : Bank) (f : Map) (s : Q) :
    finish s (program w p f) = label (f s) ∧
    (beats s (program w p f) : Int) =
      ↑(32*turns (lengths w) p f + slot (f s)) + 4*scores w p s ∧
    cells (program w p f) = area (lengths w) p f + 20*pad (lengths w) p f := by
  obtain ⟨r,z,l⟩ := append (core w p f)
    (List.replicate (pad (lengths w) p f) .pad) s
  obtain ⟨a,b,c⟩ := core_ok w p f s
  rw [(Test.spacers _ _).1,a] at r
  rw [(Test.spacers _ _).2.1] at z
  rw [(Test.spacers 0 _).2.2,c] at l
  have e : base (lengths w) p f + pad (lengths w) p f = nominal (turns (lengths w) p f) := by
    unfold pad nominal turns
    omega
  unfold nominal at e
  rw [program,r,z,l]
  exact ⟨rfl,by omega,rfl⟩

/-- The route is a specification. The bits loaded into the row use
only the packet program, the predetermined clock, and the key. -/
def make (w : Inputs) (p : Bank) (f : Map) (key : Q) : Stage where
  ops := program w p f
  turns := turns (lengths w) p f
  key := key
  route := fun s => if eval w (p s)=0 then some (f s) else none
  timing := by
    intro s
    obtain ⟨r,z,_⟩ := timing w p f s
    have nonneg : 0 ≤ scores w p s := Polynomial.nonneg _
    have iff : scores w p s=0 ↔ eval w (p s)=0 := Polynomial.zero _
    split
    · exact ⟨by omega,r⟩
    change launch _ ≤ _
    have lo : 31 ≤ slot (f s) := by unfold slot;split <;> decide
    unfold launch nominal
    omega

theorem value (w : Inputs) (p : Bank) (f : Map) (key s : Q) :
    (make w p f key).value s = if eval w (p s)=0 then f s else 0 := by
  simp only [Stage.value,make]
  split <;> rfl

theorem result (w : Inputs) (p : Bank) (f : Map) (key s : Q) :
    (make w p f key).result s = mix key (if eval w (p s)=0 then f s else 0) := by
  rw [Stage.result,value]
  rfl

theorem uniform_layout (w z : Inputs) (p : Bank) (f : Map) (k l : Q)
    (e : lengths w = lengths z) :
    (make w p f k).delay = (make z p f l).delay ∧
    (make w p f k).room = (make z p f l).room := by
  simp only [Stage.delay,Stage.room,box,make,(timing w p f 0).2.2,(timing z p f 0).2.2,e,and_self]

end Rule30.Quad.Poly
