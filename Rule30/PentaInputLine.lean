import Rule30.PentaInputStream

/-! A schedule for one output per visit on the 39-tick, 18-site
westbound Tern board. The external line moves east one site per
tick and waits at most 441 ticks at its stationary destination. -/
namespace Rule30.Penta.Slant.Difference.Input
set_option Elab.async false

structure Line where
  size : Nat
  phase : Nat
  large : 10≤size

end Rule30.Penta.Slant.Difference.Input

namespace Rule30.Penta.Slant.Difference.Input.Line
set_option Elab.async false

def block (l : Line) (k : Nat) := l.size*k+l.phase
def send (l : Line) (k : Nat) := 39*l.block k+8
def source (l : Line) (k : Nat) : Int := -18*↑(l.block k)-1
def land (l : Line) (k : Nat) := 57*l.block k+188
def slot (l : Line) (k : Nat) := (l.land k-1)/442
def admit (l : Line) (k : Nat) := 442*(l.slot k+1)
def position (l : Line) (k t : Nat) : Int := min 179 (179+↑t-↑(l.land k))
def Live (l : Line) (k t : Nat) (i : Int) :=
  l.send k≤t ∧ t≤l.admit k ∧ i=l.position k t

variable (l : Line) {k j t : Nat} {i : Int}

theorem start (k : Nat) : l.position k (l.send k)=l.source k := by
  unfold position send source land;omega

theorem distance (k : Nat) :
    (↑(l.land k):Int)-↑(l.send k)=179-l.source k ∧
    l.send k<l.land k ∧ l.land k≤l.admit k ∧ l.admit k<l.land k+442 := by
  unfold source send admit slot land;omega

theorem train (e : k<j) :
    l.send k<l.send j ∧ l.land k+570≤l.land j ∧
    l.admit k<l.land j ∧ l.slot k<l.slot j := by
  have h := Nat.mul_le_mul_left l.size (show k+1≤j by omega)
  rw [Nat.mul_succ] at h
  have := l.large
  unfold admit slot land send block
  omega

theorem flight (h : l.send k≤t) (b : t≤l.land k) :
    l.position k t=l.source k+↑(t-l.send k) := by
  have := (l.distance k).1
  unfold position;omega

theorem waiting (h : l.land k≤t) : l.position k t=179 := by
  unfold position;omega

theorem onePlace (h : l.Live k t i) (g : l.Live j t i) : k=j := by
  have a {u v : Nat} (b : u<v) (y : l.Live u t i) (z : l.Live v t i) : False := by
    have := l.train b
    unfold Live position at y z
    omega
  by_cases b : k<j
  · exact False.elim (a b h g)
  exact Nat.le_antisymm (Nat.le_of_not_gt fun c => a c g h) (by omega)

theorem right (t : Nat) :
    l.Live k (t+1) i ↔
      (t+1=l.send k ∧ i=l.source k) ∨
      (i≤179 ∧ l.Live k t (i-1)) ∨
      (i=179 ∧ t%442≠0 ∧ l.Live k t 179) := by
  rw [←l.start]
  unfold Live position admit slot land send
  omega

theorem bySlot (k n : Nat) :
    l.Live k (442*(n+1)) 179 ↔ n=l.slot k := by
  unfold Live position admit slot land send;omega

def index (l : Line) (t : Nat) := ((t-8)/39-l.phase)/l.size

theorem back (k : Nat) : l.index (l.send k)=k := by
  rw [index,send,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide),
    block,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by have := l.large;omega)]

end Rule30.Penta.Slant.Difference.Input.Line
