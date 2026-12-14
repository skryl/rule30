import Rule30.RotatingRoute

/-!
A moving address and two data bits. At a rightmost discrepancy after P
ticks, all three undergo a triangular bijection over the next P ticks.
Only sixty-four bijections are possible. The choice is fixed by the
right exterior and is independent of all three register inputs.
-/
namespace Rule30.Rotor.Retain
open Ruler

structure Triple where
  addr : Bool
  low : Bool
  high : Bool
  deriving DecidableEq, Repr

def reg (x : Row) (j : Int) : Triple := ⟨x j,x (j-1),x (j-2)⟩

def Triple.index (s : Triple) := 4*s.addr.toNat+2*s.low.toNat+s.high.toNat

def Triple.selected (s : Triple) := if s.addr then s.high else s.low

def Triple.write (s : Triple) : Triple :=
  ⟨s.addr,s.low ^^ !s.addr,s.high ^^ s.addr⟩

def Triple.read (s : Triple) : Triple :=
  ⟨!s.addr,s.low ^^ !s.addr,s.high ^^ s.addr⟩

def Triple.phase (s : Triple) : Triple :=
  ⟨s.addr,s.low ^^ !s.addr,s.high ^^ !(s.low && s.addr)⟩

theorem twice (s : Triple) :
    s.write.write=s ∧ s.write.read=⟨!s.addr,s.low,s.high⟩ := by
  rcases s with ⟨a,u,v⟩;decide +revert +kernel

/-- A bit for each address, then a bit for each address and low value. -/
structure Flux where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  deriving DecidableEq, Repr

def Flux.run (g : Flux) (s : Triple) : Triple :=
  ⟨!s.addr, s.low ^^ (if s.addr then g.b else g.a),
    s.high ^^ (if s.addr then (if s.low then g.f else g.e)
      else (if s.low then g.d else g.c))⟩

def Flux.ofNat (k : Nat) : Flux :=
  ⟨k.testBit 0,k.testBit 1,k.testBit 2,k.testBit 3,k.testBit 4,k.testBit 5⟩

def Flux.index (g : Flux) : Nat :=
  g.a.toNat+2*g.b.toNat+4*g.c.toNat+8*g.d.toNat+16*g.e.toNat+32*g.f.toNat

theorem Flux.code (g : Flux) : g.index<64 ∧ Flux.ofNat g.index=g := by
  rcases g with ⟨a,b,c,d,e,f⟩;decide +revert +kernel

def Above (x y : Row) (j : Int) := ∀ i>j, x i=y i

variable {x y z : Row} {j : Int} {t p : Nat}

theorem Above.symm (h : Above x y j) : Above y x j := fun i hi => (h i hi).symm

theorem Above.thenEq (h : Above x y j) (k : Above y z j) : Above x z j :=
  fun i hi => (h i hi).trans (k i hi)

theorem Above.after (h : Above x y j) (n : Nat) : Above (frame x n) (frame y n) j :=
  fun i hi => same (a:=j+1) (fun r hr => h r (by omega)) n i (by omega)

theorem Above.before (h : Above x y j) (e : x j=y j) : Above x y (j-1) := by
  intro i hi
  by_cases g : i=j
  · rw [g,e]
  exact h i (by omega)

theorem Above.simple (h : Above x y j) (e : reg x j=reg y j) (t : Nat) :
    reg (frame x t) j=reg (frame y t) j := by
  have p := h.before (congrArg Triple.addr e)
  have q := p.before (congrArg Triple.low e)
  have r : Above x y (j-3) := by
    rw [show j-3=j-1-1-1 by omega]
    apply q.before
    rw [show j-1-1=j-2 by omega]
    exact congrArg Triple.high e
  have s := r.after t
  rw [reg,reg,s _ (by omega),s _ (by omega),s _ (by omega)]

def delta (x : Row) (j : Int) (t : Nat) := x j ^^ frame x t j

theorem Above.delta (h : Above x y j) (t : Nat) : Retain.delta x j t=Retain.delta y j t := by
  by_cases e : x j=y j
  · rw [Retain.delta,Retain.delta,e,(h.before e).after t _ (by omega)]
  have d := (front (show Rightmost x y j from ⟨e,h⟩) t).1
  exact (show ∀ a b c d : Bool, a≠b → c≠d → (a ^^ c)=(b ^^ d) by decide) _ _ _ _ e d

def probe (x : Row) (j : Int) (a u : Bool) : Row :=
  fun i => if i=j then a else if i=j-1 then u else x i

def action (x : Row) (j : Int) (p : Nat) : Flux :=
  ⟨delta (probe x j false false) (j-1) p,delta (probe x j true false) (j-1) p,
    delta (probe x j false false) (j-2) p,delta (probe x j false true) (j-2) p,
    delta (probe x j true false) (j-2) p,delta (probe x j true true) (j-2) p⟩

theorem propagate (e : Rightmost (frame x p) x j) (h : Above y x j) :
    Above (frame y p) x j ∧ reg (frame y p) j=(action x j p).run (reg y j) := by
  have a : frame y p j=(!y j) := by
    have v : delta x j p=true := by simp [delta,Ne.symm e.1]
    rw [← h.delta] at v
    exact (show ∀ x y : Bool, (x ^^ y)=true → y=(!x) by decide) _ _ v
  have probe_ok (u : Bool) : Above y (probe x j (y j) u) (j-1) :=
    Above.before (j:=j) (fun i hi => by
      rw [probe,if_neg (by omega),if_neg (by omega),h _ hi]) (by simp [probe])
  have q : Above y (probe x j (y j) (y (j-1))) (j-2) := by
    rw [show j-2=j-1-1 by omega]
    exact (probe_ok _).before (by simp [probe,show j-1 ≠ j by omega])
  have dv {k : Int} {w : Row} (z : Above y w k) : frame y p k=(y k ^^ delta w k p) := by
    rw [← z.delta];simp [delta]
  refine ⟨(h.after p).thenEq e.2,?_⟩
  rw [reg,reg,a,dv (probe_ok false),dv q,action,Flux.run]
  cases y j <;> cases y (j-1) <;> rfl

/-- Class and driver are fixed independently of every register bit. -/
def epoch (x : Row) (p m : Nat) := frame x (p*m)

theorem later (e : Rightmost (frame x p) x j) (h : Above y x j) (m : Nat) :
    Above (epoch y p m) x j := by
  induction m with
  | zero => simpa only [epoch,Nat.mul_zero,origin]
  | succ m ih =>
    rw [epoch,Nat.mul_succ,add]
    exact (propagate e ih).1

theorem next (x : Row) (p m : Nat) : epoch x p (m+1)=frame (epoch x p m) p := by
  rw [epoch,epoch,Nat.mul_succ,add]

end Rule30.Rotor.Retain
