import Rule30.QuickLibrarySealProgram

/-!
An occupied station uses the same times on every visit, even if all
three data bits and all lower cells are replaced at launch. Removing
the perturbation above the station supplies the empty version. In both
versions the gates before the return perform the very same calculations.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

def start (n t m : Nat) := m*periodAt n+t

def atTick (y : Row) (r : Int) (n t m k : Nat) := read (moving y (start n t m+k)) r

def load (y : Row) (r : Int) (n t : Nat) (s : Keys) (m : Nat) :=
  atTick y r n t m (times s).load

def written (y : Row) (r : Int) (n t : Nat) (s : Keys) (m : Nat) :=
  atTick y r n t m (times s).write

def mixed (y : Row) (r : Int) (n t : Nat) (s : Keys) (m : Nat) :=
  atTick y r n t m (times s).xor

def tested (y : Row) (r : Int) (n t : Nat) (s : Keys) (m : Nat) :=
  atTick y r n t m (times s).test

structure Acts (y : Row) (r : Int) (n t : Nat) (s : Keys) (on : Bool) : Prop where
  store : ∀ m, written y r n t s m=flip (load y r n t s m)
  use : ∀ m, mixed y r n t s m=mix (written y r n t s m)
  select : ∀ m, tested y r n t s m=branch (written y r n t s m)
  reload : ∀ m, load y r n t s (m+1)=
    if on then (mode s).commit (load y r n t s m) else load y r n t s m

def Aligned (x : Row) (r : Int) := ∀ u<331, moving x u (r+1)=trace u ∧
    moving x u (r+2)=trace (u+56)

structure Station (x : Row) (r : Int) (n t : Nat) (s : Keys) : Prop where
  early : t<72
  deep : 3≤n
  origin : phase t (r+1)=0
  quiet : Aligned (moving x t) r
  front : Flip x (periodAt n) r
  law : ∀ y, Upper r y (moving x t) →
    read (moving y (periodAt n)) r=map true s (read y r)

variable {x y : Row} {l h r : Int} {n t : Nat} {s : Keys}

theorem spacing (g : Station x r n t s) : 331<periodAt n := by
  have hi : 2^3≤2^n := Nat.pow_le_pow_right (by decide) g.deep
  unfold periodAt
  omega

theorem ordered (g : Station x r n t s) (m : Nat) :
    start n t m+(times s).load<start n t m+(times s).write ∧
    start n t m+(times s).write<start n t m+(times s).xor ∧
    start n t m+(times s).xor<start n t m+(times s).test ∧
    start n t m+(times s).test<start n t (m+1) := by
  have e := spacing g
  have b := order s
  unfold start
  rw [Nat.succ_mul]
  omega

private theorem quietOf (g : Patch x l h) (far : r+810<l)
    (lo : t<72) (eq : phase t (r+1)=0) : Aligned (moving x t) r := by
  intro u hu
  rw [←moving_add,g.before _ (by omega),g.before _ (by omega),later,
    show r+2=r+1+1 by omega,following,eq,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem Patch.install (g : Patch x l h) (far : h-↑n+810<l) (deep : 3≤n) :
    ∃ r : Int, r≤h-↑n ∧ l-2*↑(periodAt n)≤r ∧ ∃ t s, Station x r n t s := by
  obtain ⟨r,lo,hi,b⟩ := g.locate n
  obtain ⟨t,lt,q⟩ := align (r+1)
  have f : Flip (moving x t) (periodAt n) r := by
    rw [Flip,←moving_add,Nat.add_comm]
    exact b.later t
  obtain ⟨s,law⟩ := return_map f
  exact ⟨r,hi,lo,t,s,lt,deep,q,quietOf g (by omega) lt q,b,law⟩

private theorem alignedPlate (eq : phase t (r+1)=0) : Aligned (moving plate t) r := by
  intro u _
  rw [←moving_add,diagram,later,show r+2=r+1+1 by omega,following,eq,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem Aligned.copy (a : Aligned x r) (h : Upper r y x) : Aligned y r := by
  intro u hu
  rw [above h _ _ (by omega),above h _ _ (by omega)]
  exact a _ hu

theorem Aligned.eval (a : Aligned x r) (k : Nat) (le : k≤331) :
    read (moving x k) r=seq (read x r) k := by
  induction k with
  | zero => rw [moving_zero,seq]
  | succ k ih => rw [one_step,(a k le).1,(a k le).2,ih (by omega),seq]

private theorem gates (h : ∀ m, Aligned (moving y (start n t m)) r) (s : Keys) (m : Nat) :
    written y r n t s m=flip (load y r n t s m) ∧
    mixed y r n t s m=mix (written y r n t s m) ∧
    tested y r n t s m=branch (written y r n t s m) := by
  have z := h m
  have b := order s
  have a := schedule s (read (moving y (start n t m)) r)
  dsimp only at a
  unfold written load mixed tested atTick
  simp only [moving_add y (start n t m),z.eval _ (show (times s).write≤331 by omega),
    z.eval _ (show (times s).load≤331 by omega),z.eval _ (show (times s).xor≤331 by omega),
    z.eval _ (show (times s).test≤331 by omega),a.1]
  exact ⟨trivial,a.2.1,a.2.2.1⟩

theorem Station.active (g : Station x r n t s) (a : Upper r y x) : Acts y r n t s true := by
  have ext (m : Nat) : Upper r (moving y (start n t m)) (moving x t) :=
    fun i hi => (above a _ i hi).trans (g.front.returns t m i hi)
  have clock (m : Nat) := g.quiet.copy (ext m)
  have b := gates clock s
  refine ⟨fun m => (b m).1,fun m => (b m).2.1,fun m => (b m).2.2,?_⟩
  intro m
  have le : (times s).load≤331 := by have := order s; omega
  have eq : start n t (m+1)=start n t m+periodAt n := by unfold start; rw [Nat.succ_mul]; omega
  rw [load,load,atTick,atTick,moving_add,moving_add y (start n t m),
    (clock (m+1)).eval _ le,(clock m).eval _ le,eq,moving_add,g.law _ (ext m)]
  exact (schedule s _).2.2.2

theorem Station.idle (g : Station x r n t s) (a : Upper r y plate) : Acts y r n t s false := by
  have ext (m : Nat) : Upper r (moving y (start n t m)) (moving plate t) := by
    intro i hi
    rw [above a _ _ hi,diagram,diagram,start,periodAt,
      show m*(72*2^n)=72*(m*2^n) by rw [Nat.mul_left_comm],period]
  have clock (m : Nat) := (alignedPlate g.origin).copy (ext m)
  have b := gates clock s
  refine ⟨fun m => (b m).1,fun m => (b m).2.1,fun m => (b m).2.2,?_⟩
  intro m
  have eq : start n t (m+1)+(times s).load=periodAt n+(start n t m+(times s).load) := by
    unfold start; rw [Nat.succ_mul]; omega
  have d := g.deep
  rw [load,load,atTick,atTick,eq,read,read,hold a _ _ _ (by omega),hold a _ _ _ (by omega),
    hold a _ _ _ (by omega)]
  rfl

end Rule30.Quick.Seven.Library.Seal
