import Rule30.PentaTollSwiftBootSoloDownWord
import Rule30.TwoCM

/-! Exact date of the first zero pulse on a complete countdown.
The premise is a finite ordered return check on one initial orbit.
Positive inputs need every transmitted block up to the first zero. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Down
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

def Tape (x : Row) (j : Nat) : Nat → Prop
  | 0 => Starts x j 0
  | n+1 => Starts x j (n+1) ∧ Tape x (j+(n+2)) n

def Returns (x : Row) (j : Nat) : Nat → Prop
  | 0 => True
  | n+1 => pulses x j (n+2)=segment (seen x) (j+(n+2)) (n+1) ∧ Returns x (j+(n+2)) n

def wait : Nat → Nat
  | 0 => 0
  | n+1 => n+2+wait n

theorem duration (n : Nat) : 2*(wait n+1)=(n+1)*(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wait,show n+1+1=n+2 by omega,show n+1+2=(n+1)+2 by omega,
      Nat.mul_add (n+2) (n+1) 2,Nat.mul_comm (n+2) (n+1),←ih]
    omega

variable {x : Row} {j n : Nat}

theorem exactTape (v : Live x) (a : q x j=false) :
    Tape x j n ↔ Starts x j n ∧ Returns x j n := by
  induction n generalizing j with
  | zero => simp [Tape,Returns]
  | succ n ih =>
    rw [Tape,Returns]
    apply and_congr_right
    intro h
    rw [ih h.reset,h.decrement v a]
    exact and_congr eq_comm Iff.rfl

theorem Tape.first (v : Live x) (a : q x j=false) (h : Tape x j n) :
    zero x (j+wait n)=true ∧ ∀r,r<wait n → zero x (j+r)=false := by
  induction n generalizing j with
  | zero =>
    rw [wait]
    exact ⟨(Starts.report v h 0 (by omega)).mpr ⟨rfl,a⟩,by intro r l;omega⟩
  | succ n ih =>
    obtain ⟨b,t⟩ := h
    obtain ⟨f,g⟩ := ih b.reset t
    rw [wait,←Nat.add_assoc]
    refine ⟨f,?_⟩
    intro r l
    by_cases s : r≤n+1
    · have u := b.report v r s
      simp at u
      exact u
    rw [show j+r=j+(n+2)+(r-(n+2)) by omega]
    exact g _ (by omega)

def program : Two.CM.Table := [.decX 0]
def stage (n y : Nat) : Two.CM.State := ⟨0,n,y⟩

theorem source (n y i : Nat) (l : i≤n) :
    iterateSource (Two.CM.next program) (stage n y) i=stage (n-i) y := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iterateSource,Nat.succ_sub_succ_eq_sub,show Two.CM.next program (stage (n+1) y)=stage n y by rfl]
      exact ih n (by omega)

theorem halts (n y : Nat) :
    Two.CM.finished program (iterateSource (Two.CM.next program) (stage n y) (n+1)) ∧
      ∀i,i≤n → ¬Two.CM.finished program (iterateSource (Two.CM.next program) (stage n y) i) := by
  constructor
  · rw [Two.Quotient.compose,source n y n (by omega),Nat.sub_self]
    exact Nat.le_refl 1
  intro i l
  rw [source n y i l]
  exact Nat.not_succ_le_zero 0

theorem alarm (b : Bool) (w : List Bool) (n : Nat)
    (h : Starts (control.raw b w) 0 n) (g : Returns (control.raw b w) 0 n) :
    let x := control.raw b w
    run x (69537*wait n+348) 3=true ∧
      ∀j,j<wait n → run x (69537*j+348) 3=false := by
  let v := live b w
  have f := (exactTape v (initial _) (n:=n)).mpr ⟨h,g⟩
  have m := f.first v (initial _)
  simp only [Nat.zero_add] at m
  exact m

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Down
