import Rule30.Quad.WireWord

/-!
Parse a finite controller prefix for any stationary shuttle. Each
block consumes exactly one period's worth of bits.
-/
namespace Rule30.Quad.WireWord
open Plan.Packed
open Motion (Tape Script)

def ident : Parser := fun _ a => (true,a)

theorem skip {v : Tape} {n a : Nat} (e : 0<n)
    (h : Known v n (join 1 (n-1) a 1)) :
    Known (Motion.skip v) (n-1) a := by
  intro i hi
  have k := join_left (x:=a) (y:=1) (show 0<1 by decide) hi
  simp only [bit,Nat.one_mul,Nat.add_zero] at k
  rw [←k,h i (by omega),Motion.skip,show n-1-1-i+1=n-1-i by omega]

def jump : Parser := fun n a =>
  let r := play ReturnMemory.forward n a
  (r.1,join 1 (n-10) r.2 1)

theorem jumping : valid ReturnMemory.launch 9 1 jump := by
  intro v n a size ok h
  apply emit ReturnMemory.forward (v:=Motion.skip v) _ ok
  · change Known (Motion.skip v) (n-10) _
    have t : Known v (n-9) (join 1 (n-10) (play ReturnMemory.forward n a).2 1) := h
    rw [show n-10=n-9-1 by omega] at t ⊢
    exact skip (by omega) t
  change 10+0≤n
  omega

def steps : Nat → Parser
  | 0 => ident
  | m+1 => bind 9 jump (steps m)

theorem leaving (m : Nat) :
    valid (fun v => ReturnMemory.departing v m) (9*m) 1 (steps m) := by
  induction m with
  | zero => intro v n a _ _ h;exact h
  | succ m ih =>
    rw [steps,show 9*(m+1)=9+9*m by omega]
    exact jumping.bind ih (by omega)

def trip (m : Nat) :=
  bind 28 front (bind (9*m) (steps m) (play Flight.receive))

def cost (m : Nat) := 28+(9*m+8)

theorem travels (m : Nat) : valid (Shuttle.line m) (cost m) 0 (trip m) := by
  exact send.bind ((leaving m).bind (emit Flight.receive) (by decide)) (by omega)

def returns : Nat → Parser
  | 0 => ident
  | n+1 => bind 36 (trip 0) (returns n)

theorem returning (n : Nat) :
    valid (Shuttle.inward n) (36*n) 0 (returns n) := by
  induction n with
  | zero => intro v n a _ _ h;exact h
  | succ n ih =>
    rw [returns,show 36*(n+1)=cost 0+36*n by unfold cost;omega]
    exact (travels 0).bind ih (by omega)

def hops (n : Nat) := 14+(0+14*n)

def parser (p : Shuttle.Stage) :=
  bind (cost (hops p.save)) (trip (hops p.save))
    (bind (36*p.save) (returns p.save)
      (bind (cost (hops p.read)) (trip (hops p.read))
        (bind 1 (play [(true,false)]) (returns p.read))))

theorem stage (p : Shuttle.Stage) : valid (p.load 0) (p.duration 0) 0 (parser p) := by
  rw [show p.duration 0=cost (hops p.save)+(36*p.save+
      (cost (hops p.read)+(1+36*p.read))) by
    rw [Shuttle.Stage.clock]
    unfold cost hops Shuttle.Stage.save Shuttle.Stage.read
    omega]
  exact (travels (hops p.save)).bind ((returning p.save).bind ((travels (hops p.read)).bind
    ((emit [(true,false)]).bind (returning p.read) (by omega)) (by omega)) (by omega)) (by omega)

def pair (p q : Shuttle.Stage) := bind (p.duration 0) (parser p) (parser q)

def batch (p q : Shuttle.Stage) : Nat → Parser
  | 0 => ident
  | k+1 => bind (Shuttle.period p q 0) (pair p q) (batch p q k)

def repeatLoad (p q : Shuttle.Stage) : Nat → Tape → Tape
  | 0, v => v
  | k+1, v => p.load 0 (q.load 0 (repeatLoad p q k v))

theorem validBatch (p q : Shuttle.Stage) (k : Nat) :
    valid (repeatLoad p q k) (Shuttle.period p q 0*k) 0 (batch p q k) := by
  induction k with
  | zero => intro v n a _ _ h;exact h
  | succ k ih =>
    rw [batch,show Shuttle.period p q 0*(k+1)=
      Shuttle.period p q 0+Shuttle.period p q 0*k by rw [Nat.mul_succ];omega]
    exact ((stage p).bind (stage q) (by omega)).bind ih (by omega)

theorem repeats (p q : Shuttle.Stage) (k : Nat) :
    repeatLoad p q k (Shuttle.wire p q 0)=Shuttle.wire p q 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatLoad,ih,←Shuttle.rotate q p 0,←Shuttle.rotate p q 0]

theorem confirm (p q : Shuttle.Stage) (k w n : Nat) (e : n=Shuttle.period p q 0*k)
    (h : (batch p q k n w).1=true) :
    Known (Shuttle.wire p q 0) n w := by
  have y := validBatch p q k (v:=Shuttle.wire p q 0) (by omega) h
    (fun i hi => by omega)
  rwa [repeats] at y

end Rule30.Quad.WireWord
