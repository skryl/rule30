import Rule30.BobbinLogicTailNoControl

/-! A count lock that works with a nonempty terminal controller.
After the first active sweep, the pending register still has one more
sweep to perform than the active word. If the terminal has no threes
then both see the same current phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
open Action (rep below)
open Drift (Sends)
open Ages (unitWord)
open Pulse (profile)
open Pulse.Lock (Counts drift row)
set_option Elab.async false
set_option maxRecDepth 12000

def safe (a b : Counts) :=
  ∀p : Digit, drift p a=0 → drift p b=0 → p=4

instance (a b : Counts) : Decidable (safe a b) := by unfold safe;infer_instance

def nextN (a : Counts) : Nat → Counts
  | 0 => a
  | n+1 => Pulse.Lock.step (nextN a n)

def locked (a b : Counts) :=
  (∀r : Fin 15, safe (nextN a r.val) (nextN b r.val)) ∧ nextN a 15=a ∧ nextN b 15=b

instance (a b : Counts) : Decidable (locked a b) := by unfold locked;infer_instance

theorem succ (a : Counts) (n : Nat) : nextN (Pulse.Lock.step a) n=nextN a (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nextN,ih];rfl

theorem advance {a b : Counts} (h : locked a b) : locked (Pulse.Lock.step a) (Pulse.Lock.step b) := by
  refine ⟨?_,?_,?_⟩
  · intro r
    rw [succ,succ]
    by_cases t : r.val+1=15
    · rw [t,h.2.1,h.2.2]
      exact h.1 0
    exact h.1 ⟨r.val+1,by omega⟩
  · rw [succ,nextN,h.2.1]
  · rw [succ,nextN,h.2.2]

def trap (x y t : Tape) :=
  (3:Digit)∉x ∧ (3:Digit)∉y ∧ (3:Digit)∉t ∧ 6<x.length ∧ locked (Pulse.Lock.count x) (Pulse.Lock.count y)

instance (x y t : Tape) : Decidable (trap x y t) := by unfold trap;infer_instance

theorem still (x : Tape) (h : (3:Digit)∉x) (p : Digit) : (send p x).write=p := by
  induction x generalizing p with
  | nil => rfl
  | cons i x ih =>
    have a : i≠3 := by intro g;apply h;rw [g];simp
    rw [send.cons,Fifo.next,if_neg a]
    exact ih (fun k => h (List.mem_cons_of_mem i k)) p

theorem longer (x : Tape) (h : (3:Digit)∉x) (p : Digit) : x.length≤(row p x).length := by
  induction x with
  | nil => exact Nat.zero_le _
  | cons i x ih =>
    have a : i≠3 := by intro g;apply h;rw [g];simp
    have b := ih (fun k => h (List.mem_cons_of_mem i k))
    have c := (show ∀p i : Digit,i≠3 → 0<(put p i).length by decide) p i a
    rw [Pulse.Lock.begins p i a,List.length_append,List.length_cons]
    omega

variable {x y t s h : Tape}

theorem persists (g : trap x y t) : trap (row 4 x) (row 4 y) (row 4 t) := by
  obtain ⟨a,b,c,d,e⟩ := g
  obtain ⟨f,w⟩ := Pulse.Lock.follows x a
  obtain ⟨r,j⟩ := Pulse.Lock.follows y b
  refine ⟨f,r,(Pulse.Lock.follows t c).1,Nat.lt_of_lt_of_le d (longer x a _),?_⟩
  rw [w,j]
  exact advance e

theorem stalled (g : trap x y t) (d : Sends s x s unitWord)
    (m : Sends h y h (rep [2] 5)) (e : Action.act t h=s++[3]) : False := by
  induction s generalizing x y t h with
  | nil =>
    have a : x=unitWord := d.2
    rw [a] at g
    exact (by decide : ¬6<unitWord.length) g.2.2.2.1
  | cons q s ih =>
    cases h with
    | nil => contradiction
    | cons p h =>
      rw [Action.act,List.cons_append,still _ g.2.2.1] at e
      obtain ⟨r,z⟩ := List.cons.inj e
      subst q
      have a := (Pulse.Lock.stable d).2
      have b := (Pulse.Lock.stable m).2
      have x0 : (profile (row p x)).write=0 := by
        cases s with
        | nil =>
          have f : row p x=unitWord := a.2
          have l := longer x g.1 p
          rw [f] at l
          exact False.elim ((by decide : ¬6<unitWord.length) (Nat.lt_of_lt_of_le g.2.2.2.1 l))
        | cons => exact (Pulse.Lock.stable a).1
      have y0 : (profile (row p y)).write=0 := by
        cases h with
        | nil => have f := congrArg List.length z;simp [Action.length] at f
        | cons => exact (Pulse.Lock.stable b).1
      rw [Pulse.Lock.measure p x g.1] at x0
      rw [Pulse.Lock.measure p y g.2.1] at y0
      have c : safe (Pulse.Lock.count x) (Pulse.Lock.count y) := g.2.2.2.2.1 0
      have j := c p x0 y0
      subst p
      exact ih (persists g) a b z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
