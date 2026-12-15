import Rule30.ForwardLoomGlassReference

/-! One input-independent finite layout supports all raw moves and
all moving local tests through a chosen number of source commands.
A fixed external reader can use it without an input-age argument. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch phase cost crossed)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Focus.Path (live elapsed state reaches)
open CTS (Program)

theorem reference (p : Program) (f : Rule) {n i : Nat} (l : i≤n) :
    Local f (ref p f n) i := by
  have h := (root p).all f (n+1) i (by omega)
  have g : Local f (Focus.age (ref p f n) 0) i := h.localAt 0
  apply g.transport (zero p f n)
  intro t
  rw [slot,slot,Focus.aged,Focus.location,Nat.zero_add]

def lit (x : Row) (r : Int) := x r=true ∧ x (r-1)=true

theorem pattern (x : Row) (r : Int) : lit x r ↔ read x r=(true,true) := by
  cases e : x r <;> simp [lit,read,e]

def mark (p : Plan.Target) : Rule := fun i b => decide (phase p.prog (3*i)=p.mark) && b

variable (p : Plan.Target) (k : Nat) (w : Word)

def capacity (m : Nat) := m+(p.width+1)*k+1

theorem room {i : Nat} (l : i≤k) :
    precision (3*i) (state p.prog w i).tape≤3*capacity p k w.length+1 := by
  have := Couple.sizeAt p w i
  have := Nat.mul_le_mul_left p.width l
  rw [capacity,Nat.add_mul,Nat.one_mul,precision]
  omega

theorem test {i : Nat} (l : i≤k) (a : live p.prog w i)
    {b : Bool} {v : Word} (h : (state p.prog w i).tape=b::v) :
    let n := capacity p k w.length
    let c := ref p.prog (mark p) n
    let x := observed p.prog (mark p) n w (elapsed p.prog w i)
    c.parse x (3*i) (b::v)=true ∧
    (lit x (slot c i) ↔ p.marked (state p.prog w i)) ∧
    (∀y,Move p.prog (mark p) n x y ↔ y=cost p.prog (3*i) b v) ∧
    0<cost p.prog (3*i) b v ∧
    elapsed p.prog w i+cost p.prog (3*i) b v=elapsed p.prog w (i+1) := by
  let n := capacity p k w.length
  let c := ref p.prog (mark p) n
  let x := observed p.prog (mark p) n w (elapsed p.prog w i)
  obtain ⟨r,e⟩ := reaches a
  have d := room p k w l
  rw [h] at d e
  have g : c.parse x (3*i) (b::v)=true :=
    (visible p.prog (mark p) n w _ _ _ e _ _ d).mpr ⟨rfl,rfl⟩
  refine ⟨g,?_,direct p.prog (mark p) n w e d,(crossed ..).1,?_⟩
  · have u : i≤n := by unfold n capacity;rw [Nat.add_mul,Nat.one_mul];omega
    have j := reference p.prog (mark p) u x b v g
    change lit x (slot c i) ↔ _=p.mark ∧ _=some true
    rw [pattern,j,r,h]
    simp [mark,and_comm]
  have z : live p.prog w (i+1) := by
    intro j u
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with t|rfl
    · exact a _ t
    change _≠[]
    rw [h];simp
  obtain ⟨_,_,y,_,s,t,_⟩ := Focus.Path.move (loaded p.prog (mark p) n w) rfl z
  have u := (clock p.prog (mark p) n w).rawMove (loaded p.prog (mark p) n w)
      (n:=elapsed p.prog w i) e y
  rw [←u.mp ((s y).mpr rfl)]
  exact t

end Rule30.ForwardLoom.Glass
