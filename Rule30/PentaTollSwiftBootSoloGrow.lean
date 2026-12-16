import Rule30.PentaTollSwiftBootSoloClock

/-! An expanding unary queue on the same open receiver. At the
western station the first pulse is always sent. The next tick sends
an extra symbol exactly when it is high. Both bits are literal cells
of the orbit. The waiting list is only an accounting device. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Grow
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def first (x : Row) (j : Nat) := run x (69537*j+353) (-3)
def extra (x : Row) (j : Nat) := run x (69537*j+354) (-3)
def send (x : Row) (j : Nat) :=
  first x j :: (if extra x j then [extra x j] else [])
def expand (b : Bool) : List Bool := if b then [true] else [false,true]
def Live (x : Row) := ∀j,send x j=expand (seen x j)

theorem live (p : Profile) (a : Bool) (w : List Bool) : Live (p.raw a w) := by
  intro j
  have t := p.pulses a w j
  rw [send,first,extra,t.2.2.1,t.2.2.2]
  cases seen (p.raw a w) j <;> rfl

theorem earlier (j : Nat) :
    69537*j<69537*j+353 ∧ 69537*j+353<69537*j+354 ∧
      69537*j+354<69537*(j+1) := by omega

def pending (x : Row) (seed : List Bool) : Nat → List Bool
  | 0 => seed
  | j+1 => (pending x seed j).tail ++ send x j

def Valid (x : Row) (seed : List Bool) (k n : Nat) :=
  ∀j,k≤j → j<k+n → (pending x seed j).head?=some (seen x j)

variable {x : Row} {seed : List Bool} {k n : Nat}

theorem split (x : Row) (seed : List Bool) (k n : Nat) :
    Valid x seed k (n+1) ↔
    (pending x seed k).head?=some (seen x k) ∧ Valid x seed (k+1) n := by
  constructor
  · exact fun h=>⟨h k (by omega) (by omega),fun j l u=>h j (by omega) (by omega)⟩
  rintro ⟨g,h⟩ j l u
  by_cases e : j=k
  · rwa [e]
  exact h j (by omega) (by omega)

/-- One whole word can be checked against the actual pickups.
Its output goes behind everything still waiting. -/
theorem block (h : Live x) (w rest : List Bool) (e : pending x seed k=w++rest) :
    (Valid x seed k w.length ↔ segment (seen x) k w.length=w) ∧
    (Valid x seed k w.length → pending x seed (k+w.length)=rest++w.flatMap expand) := by
  induction w generalizing k rest with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,List.nil_append,List.flatMap_nil,List.append_nil] at *
    exact ⟨⟨fun _=>rfl,fun _ j l u=>by omega⟩,fun _=>e⟩
  | cons a w ih =>
    have t : pending x seed (k+1)=w++(rest++expand (seen x k)) := by
      rw [pending,e,h,List.cons_append,List.tail_cons,List.append_assoc]
    obtain ⟨u,v⟩ := ih _ t
    refine ⟨?_,?_⟩
    · rw [List.length_cons,split,segment,List.cons.injEq,u,e,List.cons_append,List.head?_cons]
      simp only [Option.some.injEq,eq_comm (a:=a)]
    intro g
    rw [List.length_cons,split,e,List.cons_append,List.head?_cons,Option.some.injEq] at g
    rw [List.length_cons,show k+(w.length+1)=k+1+w.length by omega,v g.2,←g.1,
      List.flatMap_cons,List.append_assoc]

theorem append (x : Row) (seed : List Bool) (k n : Nat) :
    Valid x seed 0 (k+n) ↔ Valid x seed 0 k ∧ Valid x seed k n := by
  constructor
  · exact fun h=>⟨fun j l u=>h j l (by omega),fun j l u=>h j (by omega) (by omega)⟩
  rintro ⟨a,b⟩ j l u
  by_cases e : j<k
  · exact a j l (by omega)
  exact b j (by omega) (by omega)

theorem positive (x : Row) (seed : List Bool) (e : 0<seed.length) (k : Nat) :
    0<(pending x seed k).length := by
  cases k with
  | zero => exact e
  | succ k => simp [pending,send];omega

theorem counted (h : Live x) (e : 0<seed.length) (j : Nat) :
    (pending x seed (j+1)).length=(pending x seed j).length+
      (if seen x j then 0 else 1) := by
  have := positive x seed e j
  rw [pending,List.length_append,List.length_tail,h]
  cases seen x j <;> simp [expand] <;> omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Grow
