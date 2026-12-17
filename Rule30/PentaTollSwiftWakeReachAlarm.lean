import Rule30.PentaTollSwiftWakeReachCycle

/-!
A fixed three-cell alarm. Its center moves one site east on every
tick. It has two consecutive reports every eight ticks on one mode,
and none on the other. Every finite higher payload is compatible
with either mode. A change of only the generated source cell at any
date swaps the two complete future alarm sequences.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
set_option Elab.async false
set_option maxHeartbeats 2300000

def Alarm (x : Row) (j : Int) := x (j-2)=false ∧ x (j-1)=false ∧ x j=false
def Mode (x : Row) (c : Bool) := Mark x ∧ x 0=false ∧ x (-1)=false ∧ x (-2)=c
abbrev Word := Bool × Bool × Bool × Bool × Bool
def cells (x : Row) : Word := (x (-2),x (-1),x 0,x 1,x 2)
def update (w : Word) : Word :=
  let (a,b,c,d,e) := w
  (a ^^ (b || c),b ^^ (c || d),c ^^ (d || e),!d,!e)
def state (c : Bool) : Nat → Word
  | 0 => (c,false,false,false,false)
  | t+1 => update (state c t)
def zero (w : Word) := w.1=false ∧ w.2.1=false ∧ w.2.2.1=false

variable {x y : Row} {c : Bool} {t n : Nat}

theorem Mode.seed (c : Bool) (w : List Bool) : Mode (row (false::false::c::w)) c :=
  ⟨mark _,rfl,rfl,rfl⟩

theorem Mode.single : Mode (row []) false := ⟨mark _,rfl,rfl,rfl⟩

theorem Mode.evolve (h : Mode x c) (t : Nat) : cells (Ruler.frame x t)=state c t := by
  induction t with
  | zero =>
    rw [Ruler.origin,cells,h.2.1,h.2.2.1,h.2.2.2,h.1.1,h.1.2.1]
    rfl
  | succ t ih =>
    rw [state,←ih,cells,cells,step,step,step,step,step]
    simp only [show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,
      show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,Int.zero_add,
      show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,show (2:Int)+1=3 by decide,
      marker h.1,update,Bool.or_true,Bool.true_or,Bool.xor_true]

theorem statePeriod (c : Bool) (t : Nat) : state c (t+8)=state c t := by
  induction t with
  | zero => cases c <;> decide +kernel
  | succ t ih =>
    rw [show t+1+8=t+8+1 by omega,state,ih,state]

theorem stateMod (c : Bool) (t : Nat) : state c t=state c (t%8) := by
  have many (m r : Nat) : state c (r+8*m)=state c r := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,statePeriod,ih]
  exact (congrArg (state c) (Nat.mod_add_div t 8).symm).trans (many (t/8) (t%8))

theorem test (c : Bool) (t : Nat) : zero (state c t) ↔ c=false ∧ t%8<2 := by
  have table : ∀ c : Bool,∀ i : Fin 8,zero (state c i.val) ↔ c=false ∧ i.val<2 := by
    unfold zero
    decide +kernel
  rw [stateMod]
  exact table c ⟨t%8,by omega⟩

theorem Mode.alarm (h : Mode x c) (t : Nat) :
    Alarm (run x t) (↑t) ↔ c=false ∧ t%8<2 := by
  have g := test c t
  rw [←h.evolve t,zero,cells] at g
  change (Ruler.frame x t (-2)=false ∧ Ruler.frame x t (-1)=false ∧
    Ruler.frame x t 0=false) ↔ _ at g
  rw [Ruler.frame,Ruler.frame,Ruler.frame,show (-2:Int)+↑t=↑t-2 by omega,
    show (-1:Int)+↑t=↑t-1 by omega,Int.zero_add] at g
  exact g

theorem Mode.opposite (h : Mode x c) (g : Mode y (!c)) : Rightmost y x (-2) := by
  constructor
  · rw [g.2.2.2,h.2.2.2];simp
  intro i l
  by_cases a : i= -1
  · rw [a,g.2.2.1,h.2.2.1]
  by_cases b : i=0
  · rw [b,g.2.1,h.2.1]
  exact strict g.1 h.1 _ (by omega)

theorem Mode.swapped (h : Mode x c) (v : Rightmost y (run x t) (↑t-2)) (u : Nat) :
    Alarm (run y u) (↑(t+u:Nat)) ↔ c=true ∧ (t+u)%8<2 := by
  let z := row [false,false,!c]
  have f : Mode z (!c) := Mode.seed _ []
  have a := (h.opposite f).after t
  rw [show (-2:Int)+↑t=↑t-2 by omega] at a
  have same (i : Int) (l : ↑t-2≤i) : y i=run z t i := by
    by_cases b : i=↑t-2
    · rw [b]
      exact (show ∀ a b c : Bool,a≠c → b≠c → a=b by decide) _ _ _ v.1 a.1
    exact (v.2 i (by omega)).trans (a.2 i (by omega)).symm
  have later (i : Int) (l : ↑(t+u:Nat)-2≤i) : run y u i=run z (t+u) i := by
    rw [run_add]
    exact light_cone (fun j b _ => same _ (by omega))
  rw [Alarm,later _ (by omega),later _ (by omega),later _ (by omega),←Alarm,
    f.alarm,Bool.not_eq_false']

theorem Quiet.alarm {b : Int} (q : Quiet x b t n) (l : 2≤n) :
    Alarm (run x t) (b+↑t) := by
  have a := q.interval (b-2) (by omega) (by omega)
  have d := q.interval (b-1) (by omega) (by omega)
  have z := q.interval b (by omega) (by omega)
  rw [Ruler.frame,show b-2+↑t=b+↑t-2 by omega] at a
  rw [Ruler.frame,show b-1+↑t=b+↑t-1 by omega] at d
  exact ⟨a,d,z⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
