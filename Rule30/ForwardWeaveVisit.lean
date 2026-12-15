import Rule30.ForwardWeaveFill

/-!
Connect finite relay actions to the original unshifted Queue read.
Every activation uses exactly one or five more physical arrivals and
moves west to the first collision on the release pulse.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

open ForwardWave (decode turns)
open ForwardBounce (stage depth)

namespace Post
variable {p : Program} {w u : Word} {c d : Post p w} {n k : Nat}
  {b : Bool} {α : Type} {x y : Nat → α}

def command (c : Post p w) := decode (c.color 1)

theorem through (c : Post p w) : c.hit (turns c.command)=false := by
  have e : c.command=decode (c.rank%3) := by rw [command,c.grade]
  rw [hit,c.date]
  exact (ForwardWave.action c.first e).pass.2

structure Send (c d : Post p w) (v : Digit) (x y : Nat → α) : Prop where
  choice : c.command=v
  link : Link c d (turns v) x y

theorem transmit (c : Post p w) (x : Nat → α) :
    ∃ d y, Send c d c.command x y := by
  obtain ⟨d,a⟩ := c.gate _ c.through
  obtain ⟨y,b⟩ := a.wire x
  exact ⟨d,y,rfl,b⟩

theorem Send.unique {v z : Digit} {e : Post p w} {a : Nat → α}
    (f : Send c d v x y) (g : Send c e z x a) : d=e ∧ v=z ∧ y=a := by
  have h := f.choice.symm.trans g.choice
  subst z
  have t := f.link.unique g.link
  exact ⟨t.1,rfl,t.2⟩

theorem Send.date {v : Digit} (h : Send c d v x y) :
    d.time 0=c.time 0+2^c.rank*turns v := by
  rw [←h.link.contact,c.date]

/-- Coordinates of a genuine read, possibly the extra zero at the
initial end. The second inequality will ensure a starting broad slot. -/
structure Open (c : Post p w) (n : Nat) (u : Word) : Prop where
  date : launch 0 w+c.time 0=stage n u
  early : c.time 0≤2*2^(3*n)

theorem Open.rank (h : c.Open n u) : c.rank=depth n u := by
  have v := ForwardBounce.point_depth false n u
  change ForwardBounce.AtLevel (stage n u) _ at v
  rw [←h.date] at v
  exact ForwardWave.contactUnique c.first (ForwardWave.installed.mpr v)

theorem Open.bit (h : c.Open n (b::u)) : c.command=some b := by
  rw [command,c.grade,h.rank]
  cases b <;> simp [decode,depth]

theorem Open.extra (h : c.Open n []) : c.command=some false := by
  rw [command,c.grade,h.rank]
  simp [decode,depth]

theorem Open.earlyEnough (h : c.Open n u) (l : 3*n+3≤k) : c.Fits (2^k) := by
  have e := Nat.le_of_dvd (Nat.two_pow_pos k) (Nat.pow_dvd_pow 2 l)
  rw [Nat.pow_add,show 2^3=8 from rfl] at e
  refine ⟨by have := h.early;omega,?_⟩
  rw [h.rank]
  apply Nat.le_of_dvd (Nat.two_pow_pos _)
  apply Nat.pow_dvd_pow
  unfold depth
  split <;> omega

theorem Open.pop (h : c.Open n (b::u)) (f : Send c d (some b) x y) :
    d.Open (n+1) u := by
  constructor
  · rw [f.date,h.rank]
    exact ForwardWave.pop h.date
  rw [f.date,h.rank,Nat.mul_succ 3 n,Nat.pow_add _ _ 3]
  have z := h.early
  cases b
  · change c.time 0+2^(3*n+1)*5≤2*(2^(3*n)*8)
    rw [Nat.pow_succ]
    omega
  change c.time 0+2^(3*(n+1))*1≤2*(2^(3*n)*8)
  rw [Nat.mul_succ 3 n,Nat.pow_add _ _ 3,show 2^3=8 from rfl]
  omega

def End (c : Post p w) (n : Nat) := launch 0 w+c.time 0=12*2^(3*n)

theorem Open.drain (h : c.Open n []) (f : Send c d (some false) x y) : d.End n := by
  rw [End,f.date,h.rank]
  exact ForwardWave.endAge h.date

theorem End.rank (h : c.End n) : c.rank=3*n+2 :=
  ForwardWave.contactUnique c.first (ForwardWave.endAction p h).1

theorem End.done (h : c.End n) : c.command=none := by
  rw [command,c.grade,h.rank]
  simp [decode]

theorem End.finish (h : c.End n) (f : Send c d none x y) :
    d.rank=3*n+4 ∧ Begin p w d.rank (d.time 0) := by
  have g : Begin p w (3*n+4) (d.time 0) := by
    refine ⟨d.positive,?_⟩
    rw [f.date,h.rank,show turns none=1 from rfl,Nat.mul_one]
    exact ForwardWave.endPower h
  have y := ForwardWave.contactUnique d.first g.hit
  exact ⟨y,by rw [y];exact g⟩

theorem firstPost (p : Program) (w : Word) : ∃ c : Post p w, c.time 0=1 ∧ c.Open 0 w := by
  have h := ForwardBounce.point_depth false 0 w
  change ForwardBounce.AtLevel (stage 0 w) _ at h
  rw [←ForwardWave.start] at h
  obtain ⟨c,_,e⟩ := create (p:=p) (ForwardWave.installed.mpr h) Nat.zero_lt_one
  exact ⟨c,e,by constructor <;> rw [e];exact ForwardWave.start w;decide⟩

end Post
end Rule30.ForwardWeave
