import Rule30.DrumPitchLogicNinePanel

/-! Assisted return at one fixed affine date per raw lamp. A finite
set of high dates can be added independently by the initializer. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open Penta
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

abbrev Stream := Nat → Row × Bool
def start (f : Stream) (j : Nat) := Cord.set (f j).1 (f j).2
def data (f : Stream) (j k : Nat) := Tern.lamp (start f j) (6*k+2)
def alarm (f : Stream) (j k : Nat) := Tern.lamp (start f j) (6*k+3)

def playFrom (x₀ : Row) (d : Nat) (pos : 0<d) (init : Nat → Bool) (i : Nat) : Row × Bool :=
  let x := if i=0 then x₀ else
    let a := playFrom x₀ d pos init (i-1)
    Tern.frame (Cord.set a.1 a.2) 54
  let b := if i<d then false else
    let k := i-d
    let a := playFrom x₀ d pos init (k/9)
    Tern.lamp (Cord.set a.1 a.2) (6*(k%9)+2)
  (x,init i || b)
termination_by i
decreasing_by all_goals omega

structure Line (p : Plan) (d : Nat) (init : Nat → Bool) (f : Stream) : Prop where
  seed : ∀i,i<5 → (f 0).1 i=Radix.seed p i
  advance : ∀j,(f (j+1)).1=Tern.frame (start f j) 54
  receive : ∀i,(f i).2=true ↔ init i=true ∨ ∃j k,k<9 ∧ data f j k=true ∧ i=d+9*j+k

theorem actualFrom (p : Plan) (d : Nat) (pos : 0<d) (init : Nat → Bool)
    (x₀ : Row) (h : ∀i,i<5 → x₀ i=seed p i) :
    Line p d init (playFrom x₀ d pos init) := by
  constructor
  · intro i l; rw [playFrom,if_pos rfl]; exact h i l
  · intro j
    rw [playFrom,if_neg (Nat.succ_ne_zero j)]
    simp only [Nat.add_sub_cancel,start]
  intro i
  rw [playFrom]
  dsimp only
  rw [Bool.or_eq_true]
  apply or_congr_right
  split
  · constructor
    · intro h; contradiction
    rintro ⟨j,k,h,_,e⟩
    omega
  constructor
  · intro h
    exact ⟨(i-d)/9,(i-d)%9,by omega,h,by omega⟩
  rintro ⟨j,k,h,a,e⟩
  rw [show (i-d)/9=j by omega,show (i-d)%9=k by omega]
  exact a

def play (p : Plan) := playFrom (seed p)

theorem actual (p : Plan) (d : Nat) (pos : 0<d) (init : Nat → Bool) :
    Line p d init (play p d pos init) :=
  actualFrom p d pos init (seed p) (fun _ _ => rfl)

def phase (p : Plan) (f : Stream) : Nat → Bool
  | 0 => false
  | j+1 => xor (phase p f j) ((f j).2 && (p j).toggle)

variable {p : Plan} {d : Nat} {init : Nat → Bool} {f : Stream}

theorem Line.armed (h : Line p d init f) (j : Nat) :
    Armed p j (f j).1 (phase p f j) := by
  induction j with
  | zero => rw [phase]; exact bootFrom p _ h.seed
  | succ j ih =>
    rw [h.advance,phase]
    exact ih.next _

theorem Line.lamps (h : Line p d init f) (j k : Nat) (l : k<9) :
    let u := Duplex.mk (f j).2 (phase p f j)
    data f j k=output (p j) u k ∧ alarm f j k=flag (p j) u k :=
  (runSlot ((h.armed j).accept _ 0)).2.2 k l

theorem Line.contact (h : Line p d init f) (j : Nat) :
    (f j).1 (-1)=false ∧ (f j).1 2=phase p f j ∧
    start f j (-1)=(f j).2 ∧ (∀i,i≠ -1 → start f j i=(f j).1 i) :=
  ⟨(h.armed j).pins.1,(h.armed j).pins.2,rfl,Cord.replace _ _⟩

theorem Line.quiet (h : Line p d init f) (j i : Nat) (lo : 0<i) (hi : i<54) :
    Tern.pin (start f j) i=false :=
  (runSlot ((h.armed j).accept _ 0)).2.1 i lo hi

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
