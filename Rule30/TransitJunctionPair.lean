import Rule30.TransitJunctionProgram
import Rule30.TransitPanelHandoff

/-!
The two panels display the same three operands in different orders.
Calibrate the upper load and write together for each visit. One
constant instruction suffices below. Its two conditional writes
return as the next two inputs, even on separately initialized rows.
-/
namespace Rule30.Transit.Junction
open Ruler Panel

def preset (s t : Data) : Gate :=
  ⟨s.a ^^ t.a,fun _ => s.b ^^ t.b,fun _ _ => s.d ^^ t.d⟩

theorem preset_ok (s t : Data) : (preset s t).act s=t := by
  simp [Gate.act,preset]

variable (v : Bridge) (f : Test)

/-- Only the two observation dates of visit n are used from this program. -/
def upper (n : Nat) : Program :=
  ⟨preset (v.entry v.x) (input f n),
    fun m => if m=n then logic f else ⟨Gate.id,fun _ _ => false⟩⟩

def lower : Program := ⟨preset (v.target v.x) ⟨false,true,true⟩,fun _ => bottom⟩

theorem lower_loop : Loop (lower v) 1 := fun _ => rfl

theorem high_op (n : Nat) : (upper v f n) n=logic f := if_pos rfl

theorem high_gate (n : Nat) :
    (upper v f n).state n=preset (v.entry v.x) (input f n) := by
  suffices h : ∀ m≤n, (upper v f n).state m=preset (v.entry v.x) (input f n) from
    h n (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro;rw [Program.first];rfl
  | succ m ih =>
    intro h
    rw [Program.next,ih (by omega)]
    simp only [upper,if_neg (show m≠n by omega),Gate.stop]

theorem high_data (n : Nat) :
    ((upper v f n).state n).act (v.entry v.x)=input f n := by
  rw [high_gate,preset_ok]

theorem high_answer (n : Nat) :
    ((upper v f n).state (n+1)).act (v.entry v.x)=output n := by
  rw [Program.next,Gate.composed,high_data,high_op]
  simp [logic,input,Gate.act,output]

theorem low_data (n : Nat) :
    ((lower v).state (n+1)).act (v.target v.x)=rotate (output n) := by
  induction n with
  | zero =>
    rw [Program.next,Program.first,Gate.composed]
    simp only [lower,preset_ok]
    rfl
  | succ n ih =>
    rw [Program.next _ (n+1),Gate.composed,ih]
    exact (changed _).trans (follows n)

def fetch (n : Nat) := v.first+v.up.load (upper v f n) n
def send (n : Nat) := v.send (upper v f n) n
def useAt (n : Nat) := v.second+v.down.load (lower v) (n+1)
def reply (n : Nat) := v.second+v.down.write (lower v) (n+1)

theorem fetched (n : Nat) :
    read (frame v.x (fetch v f n)) (v.j+3)=input f n := by
  have h := v.ready.upper.input (upper v f n) n
  rw [v.high.2.1,← add] at h
  exact h.trans (high_data v f n)

theorem sent (n : Nat) :
    read (frame v.x (send v f n)) (v.j+3)=output n := by
  have h := v.ready.upper.output (upper v f n) n
  rw [v.high.2.1,← add] at h
  exact h.trans (high_answer v f n)

theorem consumed (n : Nat) :
    read (frame v.x (useAt v n)) v.j=rotate (output n) := by
  have h := v.ready.lower.input (lower v) (n+1)
  rw [v.low.2.1,← add] at h
  exact h.trans (low_data v n)

theorem answered (n : Nat) :
    read (frame v.x (reply v n)) v.j=rotate (output (n+1)) := by
  have h := v.ready.lower.output (lower v) (n+1)
  rw [v.low.2.1,← add] at h
  exact h.trans (low_data v (n+1))

theorem shared_bit (n : Nat) :
    frame v.x (send v f n) v.j=(output n).d := by
  rw [send,v.ready.write,high_answer]

end Rule30.Transit.Junction
