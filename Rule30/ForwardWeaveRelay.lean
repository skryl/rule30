import Rule30.ForwardWeavePost

/-!
Release a live trit stream. On the first physical collision a fresh relay
saves its head. On every passage it fills a blank digit from the current
production if the head was one. The trit stream after that operation
is the next tape, including on infinite cyclic tag runs.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)


/-- A live relay with its complete incoming history. Neither this history nor
the post's coordinates are local state. They specify the signals at the port. -/
structure Port (p : Program) (w : Word) where
  post : Post p w
  slot : Fin p.size
  input : Nat → Digit

namespace Port
variable {p : Program} {w : Word} (r : Port p w)

def production : Word := if r.input 0=some true then p.rules r.slot else []

def turn : Fin p.size :=
  if r.input 0=none then r.slot else ⟨(r.slot.val+1)%p.size,Nat.mod_lt _ p.positive⟩

/-- State at arrival n. The recurrence uses one member of a fixed finite
set, held on the collision ray between arrivals. -/
def reg : Nat → Register r.production
  | 0 => count _ 0
  | n+1 =>
    if r.post.hit n then reg n else advance r.production (reg n) (r.input n)

def output (n : Nat) : Digit := write r.production (r.reg n) (r.input n)

/-- A link to the fresh collision reached on the first continued pulse.
Every subsequent arrival there uses another continued pulse here. -/
structure Pass (v : Port p w) : Prop where
  phase : v.slot=r.turn
  data : r.post.Link v.post 1 r.output v.input

structure Represents (q : Config p) : Prop where
  pure : Begin p w r.post.rank (r.post.time 0)
  slot : r.slot=q.phase
  tape : r.input=stream q.tape

variable {r} {q : Config p} {v : Port p w}

theorem Pass.unique {u : Port p w} (h : r.Pass v) (g : r.Pass u) : v=u := by
  obtain ⟨e,f⟩ := h.data.unique g.data
  have y := h.phase.trans g.phase.symm
  cases v
  cases u
  simp only at e f y
  subst_vars
  rfl

theorem Represents.opening (g : r.Represents q) : r.input 0=q.tape.head? := by
  rw [g.tape,begin]

theorem Represents.turn (g : r.Represents q) : r.turn=(CTS.next q).phase := by
  apply Fin.ext
  cases h : q.tape <;> simp [Port.turn,g.opening,g.slot,CTS.next,h]

theorem Represents.put (g : r.Represents q) :
    (CTS.next q).tape=q.tape.tail++r.production := by
  rw [production,g.opening,g.slot,CTS.next]
  cases h : q.tape with
  | nil => simp [h]
  | cons b v => cases b <;> simp

theorem Represents.polarity (g : r.Represents q) (n : Nat) :
    r.post.hit n=decide (n%2=0) := by
  rw [Post.hit,r.post.date]
  exact (g.pure.polarity n).2

theorem Represents.odd (g : r.Represents q) (n : Nat) :
    r.post.hit (2*n)=true ∧ r.input (2*n)=q.tape.head? := by
  constructor
  · rw [g.polarity,decide_eq_true (by omega)]
  rw [g.tape]
  cases q.tape with
  | nil => rfl
  | cons => rw [head];rfl

theorem Represents.even (g : r.Represents q) (n : Nat) :
    r.post.hit (2*n+1)=false ∧ r.input (2*n+1)=stream q.tape.tail n := by
  constructor
  · rw [g.polarity,decide_eq_false (by omega)]
  rw [g.tape]
  cases q.tape with
  | nil => rfl
  | cons => rw [tail];rfl

theorem Represents.stored (g : r.Represents q) (n : Nat) :
    r.reg (2*n)=prior r.production q.tape.tail n := by
  induction n with
  | zero => simp [reg,prior]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,reg,reg,(g.odd n).1,(g.even n).1,
      (g.even n).2,ih]
    exact (append r.production q.tape.tail n).1

theorem Represents.digit (g : r.Represents q) (n : Nat) :
    r.output (2*n+1)=stream (CTS.next q).tape n := by
  rw [g.put,output,reg,(g.odd n).1,(g.even n).2,g.stored]
  exact (append r.production q.tape.tail n).2

theorem Represents.sends (g : r.Represents q) : ∃ v, r.Pass v := by
  obtain ⟨d,u⟩ := r.post.gate 1 (g.even 0).1
  obtain ⟨y,h⟩ := u.wire r.output
  exact ⟨⟨d,r.turn,y⟩,rfl,h⟩

theorem Represents.address (g : r.Represents q) (h : r.Pass v) :
    v.post.rank=r.post.rank+1 ∧ Begin p w v.post.rank (v.post.time 0) := by
  have u := h.data.contact
  rw [r.post.date 1,Nat.mul_one] at u
  have z := g.pure.forward.2
  rw [u] at z
  obtain l := ForwardWave.contactUnique v.post.first z.hit
  exact ⟨l,by rw [l];exact z⟩

theorem Represents.sameLaunch (g : r.Represents q) (h : r.Pass v) (n : Nat) :
    r.post.time (2*n+1)=v.post.time n := by
  rw [v.post.date,←h.data.contact,(g.address h).1,r.post.date 1,r.post.date (2*n+1),
    Nat.pow_succ,Nat.mul_succ (2^r.post.rank) (2*n),Nat.mul_one,Nat.mul_assoc]
  omega

/-- The invariant advances on the first continuing pulse, and covers
every incoming symbol at the new port for all subsequent time. -/
theorem Represents.step (g : r.Represents q) (h : r.Pass v) : v.Represents (CTS.next q) :=
  ⟨(g.address h).2,h.phase.trans g.turn,
    funext fun n => (h.data.value (g.sameLaunch h n)).trans (g.digit n)⟩

end Port
end Rule30.ForwardWeave
