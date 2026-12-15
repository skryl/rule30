import Rule30.DoubleTapePentRadixPass

/-!
Infinite stationary feedback, with programs and input bits supplied
independently of the evolving pair of registers. Input row computation
only inverts a finite number of passes at each requested site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix
open Routing.Op
open Prime (Reg digit)
set_option Elab.async false

abbrev Program := Nat → Pass

def build (p : Program) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (p i).make (build p (i+1) n)

def tape (p : Program) (i : Nat) : Row := fun j => build p i (((-j).toNat+6683)/6684) j

def input (p : Program) (s : Reg) : Row := fun j =>
  if j< -2 then tape p 0 (j+2) else Pent.select (seed 4) (mode s) j

def clock (p : Program) : Nat → Nat
  | 0 => 0
  | i+1 => clock p i+(p i).period

def state (p : Program) (s : Reg) : Nat → Reg
  | 0 => s
  | i+1 => (p i).dest (state p s i)

def Ready (p : Program) (i : Nat) (x : Row) (s : Reg) := Down x (tape p i) ∧ Mode x (mode s)

variable {p : Program} {i k m n : Nat} {x : Row} {s : Reg}

theorem built (p : Program) (i : Nat) (hn : k≤n) (hm : k≤m) :
    Pins (build p i n) (6684*k) (build p i m) := by
  induction k generalizing n m i with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [build,build]
        exact fun j lo hi => (p i).preserve (ih (i+1) (by omega : k≤n) (by omega : k≤m))
          j (by have := (p i).timing;omega) hi

theorem pins (p : Program) (i n : Nat) : Pins (tape p i) (6684*n) (build p i n) :=
  fun j lo hi => built p i (Nat.le_refl (((-j).toNat+6683)/6684)) (by omega) j (by omega) hi

theorem supply (p : Program) (i : Nat) :
    LeftEq (tape p i) ((p i).make (tape p (i+1))) := by
  intro j hi
  let k := ((-j).toNat+6683)/6684
  have e := pins p i (k+1) j (by unfold k;omega) hi
  rw [build] at e
  exact e.trans ((p i).preserve (pins p (i+1) k) j (by unfold k;omega) hi).symm

theorem start (p : Program) (s : Reg) : Ready p 0 (input p s) s := by
  refine ⟨?_,((seed_ready 4).select (mode s)).copy (fun _ _ => if_neg (by omega))⟩
  intro i hi
  rw [shift,input,if_pos (by omega),show i+ -2+2=i by omega]

theorem exterior (p : Program) (s r : Reg) (j : Int)
    (a : j≠ -2) (b : j≠7) (c : j≠9) (d : j≠18) (e : j≠19) (f : j≠27) (g : j≠31) : input p s j=input p r j := by
  simp [input,Pent.select,change,a,b,c,d,e,f,g]

theorem blank (p : Program) (s : Reg) (j : Int) (hi : 44≤j) : input p s j=false := by
  rw [input,if_neg (by omega),Pent.blank _ _ hi]

theorem Ready.prepared (h : Ready p i x s) :
    Down x ((p i).make (tape p (i+1))) := LeftEq.trans h.1 (supply p i)


theorem Ready.installed (a : Ready p i x s) :
    (p i).Installed x (tape p (i+1)) s := ⟨a.prepared,a.2⟩

theorem Ready.step (a : Ready p i x s) :
    Ready p (i+1) (run x (p i).period) ((p i).dest s) := a.installed.send

theorem Ready.edited (a : Ready p i x s) :
    Ready p (i+1) (run ((p i).edit x) ((p i).period-(p i).date)) ((p i).flip.dest s) :=
  a.installed.returned

theorem Ready.read (a : Ready p i x s) : Radix.read x=s := (local_read a.2).1

theorem Ready.pin (a : Ready p i x s) :
    (p i).written x=digit (p i).bit s := a.installed.output

theorem Ready.reuse (a : Ready p i x s) (h : (p i).div=true) :
    let z := run x (p i).period
    let y := run ((p i).edit x) ((p i).period-(p i).date)
    saved z=(p i).written x ∧ saved y=(!(p i).written x) ∧
    (p (i+1)).incoming z=(p (i+1)).bit ∧ (p (i+1)).incoming y=(p (i+1)).bit ∧
    (p (i+1)).written z=((p (i+1)).bit ^^ (p i).written x ^^ carry z) ∧
    (p (i+1)).written y=((p (i+1)).bit ^^ !(p i).written x ^^ carry y) := by
  obtain ⟨r,g⟩ := a.installed.feedback h
  have c := a.step.installed.adder.1
  have d := a.edited.installed.adder.1
  rw [a.step.installed.input,r] at c
  rw [a.edited.installed.input,g] at d
  exact ⟨r,g,a.step.installed.input,a.edited.installed.input,c,d⟩

theorem execute (p : Program) (q : Reg) (i : Nat) :
    Ready p i (run (input p q) (clock p i)) (state p q i) := by
  induction i with
  | zero => exact start p q
  | succ i ih =>
    rw [clock,Rule30.run_add,state]
    exact ih.step

theorem observed (p : Program) (q : Reg) (i : Nat) :
    read (run (input p q) (clock p i))=state p q i ∧
    run (input p q) (clock p i+(p i).date) (p i).site=digit (p i).bit (state p q i) := by
  rw [Rule30.run_add]
  exact ⟨(execute p q i).read,(execute p q i).pin⟩

theorem single (p : Program) (j : Int) :
    input p Prime.empty j≠input p (true,false) j ↔ j= -2 := by
  rw [input,input]
  split
  · simp;omega
  exact Pent.single _ _

theorem repeated (h : ∀ j, i≤j → p (j+k)=p j) : tape p (i+k)=tape p i := by
  have eq (j : Nat) (hj : i≤j) (n : Nat) : build p (j+k) n=build p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [build,build,h _ hj,show j+k+1=j+1+k by omega,ih (j+1) (by omega)]
  funext j
  exact congrFun (eq i (Nat.le_refl _) _) j

theorem later (p : Program) (i k : Nat) : clock p i+k≤clock p (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc i k 1,clock]
    have := (p (i+k)).timing
    omega


def evolve (p : Program) (i : Nat) (q : Reg) : Nat → Reg
  | 0 => q
  | n+1 => (p (i+n)).dest (evolve p i q n)

def elapsed (p : Program) (i n : Nat) := clock p (i+n)-clock p i

theorem Ready.progress (a : Ready p i x s) (n : Nat) :
    Ready p (i+n) (run x (elapsed p i n)) (evolve p i s n) := by
  induction n with
  | zero => simpa only [elapsed,evolve,Nat.add_zero,Nat.sub_self,run] using a
  | succ n ih =>
    have h := later p i n
    rw [show elapsed p i (n+1)=elapsed p i n+(p (i+n)).period by
      unfold elapsed;rw [←Nat.add_assoc i n 1,clock];omega,
      Rule30.run_add,evolve,←Nat.add_assoc i n 1]
    exact ih.step

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix
