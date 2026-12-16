import Rule30.TrackFlagGlideArithmetic

/-! Observing two neighboring rays through m consecutive blank
ticks determines a whole length-2m blank interval in their first row.
The very next high from its eastern neighbor must arrive at tick m. -/
namespace Rule30.TrackFlag.Walk
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1900000

theorem update (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i=localRule (frame x t i) (frame x t (i+1)) (frame x t (i+2)) := by
  simp only [frame,run,step,Int.natCast_add,Int.natCast_one]
  rw [show i+(↑t+1)-1=i+↑t by omega,show i+(↑t+1)=i+1+↑t by omega,
    show i+1+↑t+1=i+2+↑t by omega]

theorem spread {x : Row} {t : Nat} {r : Int} (a : frame x t r=false)
    (b : frame x (t+1) r=false) :
    frame x t (r+1)=false ∧ frame x t (r+2)=false := by
  simpa [update,a,localRule] using b

theorem cover {x : Row} {t : Nat} {r : Int} (n : Nat)
    (a : frame x t r=false)
    (b : ∀i,r≤i → i≤r+n → frame x (t+1) i=false) :
    ∀i,r≤i → i≤r+n+2 → frame x t i=false := by
  induction n with
  | zero =>
    obtain ⟨u,v⟩ := spread a (b _ (by omega) (by omega))
    intro i l k
    rcases (show i=r ∨ i=r+1 ∨ i=r+2 by omega) with e|e|e <;> rwa [e]
  | succ n ih =>
    have f := ih fun i l k => b i l (by omega)
    have y := (spread (f (r+↑n+1) (by omega) (by omega)) (b _ (by omega) (by omega))).2
    intro i l k
    by_cases d : i=r+↑n+1+2
    · rwa [d]
    exact f i l (by omega)

def quiet (x : Row) (t : Nat) (r : Int) :=
  frame x t r=false ∧ frame x t (r+1)=false

def clear (x : Row) (t : Nat) (r : Int) (n : Nat) :=
  ∀i,r≤i → i<r+2*↑n → frame x t i=false

variable {x : Row} {t n : Nat} {r : Int}

theorem advance (h : clear x t r (n+1)) : clear x (t+1) r n := by
  intro i a b
  rw [update,h i a (by omega),h (i+1) (by omega) (by omega),
    h (i+2) (by omega) (by omega)]
  rfl

theorem closed (h : clear x t r (n+1)) : quiet x t r :=
  ⟨h _ (by omega) (by omega),h _ (by omega) (by omega)⟩

theorem triangle (x : Row) (t : Nat) (r : Int) (n : Nat) :
    (∀j,j<n → quiet x (t+j) r) ↔ clear x t r n := by
  induction n generalizing t with
  | zero =>
    simp only [clear,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    exact ⟨fun _ i l k => by omega,fun _ j u => by omega⟩
  | succ n ih =>
    constructor
    · intro h
      have y : quiet x t r := h 0 (by omega)
      have g : clear x (t+1) r n :=
        (ih _).mp fun j l => by rw [show t+1+j=t+(j+1) by omega];exact h _ (by omega)
      by_cases d : n=0
      · intro i a b
        rcases show i=r ∨ i=r+1 by omega with e|e
        · rw [e];exact y.1
        rw [e];exact y.2
      intro i a b
      exact cover (2*n-1) y.1 (fun k l u => g k l (by omega)) i a (by omega)
    intro h j l
    cases j with
    | zero => exact closed h
    | succ j =>
      rw [show t+(j+1)=t+1+j by omega]
      exact (ih _).mpr (advance h) _ (by omega)

theorem crest (h : clear x t r n) (v : frame x t (r+2*↑n)=true) :
    frame x (t+n) r=true := by
  induction n generalizing t with
  | zero => simpa using v
  | succ n ih =>
    rw [show t+(n+1)=t+1+n by omega]
    apply ih (advance h)
    rw [update,h _ (by omega) (by omega),h _ (by omega) (by omega),
      show r+2*↑n+2=r+2*↑(n+1:Nat) by omega,v]
    rfl

theorem before (h : ∀i,r≤i → i≤r+2*↑n → frame x t i=false) :
    frame x (t+n) r=false := by
  induction n generalizing t with
  | zero => exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [show t+(n+1)=t+1+n by omega]
    apply ih
    intro i a b
    rw [update,h i a (by omega),h (i+1) (by omega) (by omega),
      h (i+2) (by omega) (by omega)]
    rfl

end Rule30.TrackFlag.Walk
