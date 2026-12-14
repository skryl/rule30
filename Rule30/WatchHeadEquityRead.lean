import Rule30.WatchHeadEquityClock

/-!
Find the current station by looking at one cell at each candidate.
Past the initial station there are at most two waits. No later
station can show an arrival during the next 92 ticks. An exact
bounded scan at the current station then gives the actual difference.
-/
namespace Rule30.HeadEquity
open Ruler (frame add)
open Quad.Glider
open Quad.Glider.Tally (Pending Stream deck)
open HeadRates (shift)

def hit (x : Row) (r i : Nat) := !(frame x (46*i) (edge r+1))
def seen (x : Row) (r : Nat) := hit x r 0 || hit x r 1 || hit x r 2

def scan (x : Row) (u : Nat) : Nat → Nat
  | 0 => u
  | k+1 => if seen x (u+k+1) then u+k+1 else scan x u k

def locate (x : Row) (r : Nat) :=
  scan (shift x (clock x r)) (origin x r) (clock x r/3818-origin x r)

def delay (x : Row) (r : Nat) :=
  Odometer.first (hit (shift x (clock x r)) (locate x r)) (origin x r+2)

def decode (x : Row) (r : Nat) : State :=
  let i := locate x r
  let v := (clock x r-3818*i)/46
  ⟨v+delay x r,v,i⟩

variable {x : Row} {j : Int} {u r n t i : Nat} {p : Tape} {s : State} {z : Stream}

theorem quiet (h : Table.Stable x j 44 t) (e : 46*i<t) :
    frame x (46*i) (j+1)=true := by
  have b := h (46*i) e
  rw [Table.line_eq (s:=44) (by omega)] at b
  exact (b 1 (by decide)).symm.trans (by decide)

theorem arrival (h : Pending x (edge r) n z) (e : i≤n) :
    hit x r i=(i==n) := by
  rw [hit]
  by_cases a : i=n
  · rw [a,h.arrival.bits.2.1]
    simp
  rw [quiet h.quiet (by omega)]
  simp [a]

theorem Low.later (h : Low x s p) (k : Nat) (pos : s.r<k) (e : i≤2) :
    hit x k i=false := by
  have t : Pending x (edge s.r) s.gap (cards p s.r) := h
  rw [hit]
  change Bool.not _=Bool.not true
  apply congrArg Bool.not
  by_cases a : i<s.gap
  · have b := (t.wait (t:=46*i) (by omega)).align (u:=0) (by omega)
    have q := Tally.seam (b (2*(k-s.r)-1))
    rw [show Tally.slot (edge s.r) (2*(k-s.r)-1)=edge k by unfold Tally.slot edge;omega] at q
    exact (q 1 (by decide)).symm.trans (by decide)
  have d := t.ready.run (k-s.r)
  have g := Tally.offset (Tally.tail (program p) s.r) (k-s.r)
  rw [show edge s.r-5048*↑(k-s.r)=edge k by unfold edge;omega] at d
  have v := quiet d.quiet (i:=i-s.gap) (by omega)
  rwa [←add,show 46*s.gap+46*(i-s.gap)=46*i by omega] at v

theorem Low.present (h : Low x s p) (a : s.Valid u) (g : u<s.r) :
    seen x s.r=true := by
  have t := a.indexed g
  have q : hit x s.r s.gap=true := (arrival h (Nat.le_refl _)).trans (by simp)
  rw [seen]
  rcases (show s.gap=0 ∨ s.gap=1 ∨ s.gap=2 by omega) with z|z|z <;>
    rw [z] at q <;> simp [q]

theorem Low.select (h : Low x s p) (a : s.Valid u) (n : Nat) (e : s.r≤u+n) :
    scan x u n=s.r := by
  have q := a.index
  induction n with
  | zero => rw [scan];omega
  | succ n ih =>
    rw [scan]
    by_cases m : s.r=u+n+1
    · rw [←m,h.present a (by omega),if_pos rfl]
    have w : seen x (u+n+1)=false := by
      rw [seen,h.later _ (by omega) (by decide),h.later _ (by omega) (by decide),
        h.later _ (by omega) (by decide)]
      rfl
    rw [w,if_neg (by decide)]
    exact ih (by omega)

theorem Low.read (h : Low x s p) (a : s.Valid u) :
    Odometer.first (hit x s.r) (u+2)=s.gap := by
  have b := a.bound
  have p : hit x s.r s.gap=true := (arrival h (Nat.le_refl _)).trans (by simp)
  obtain ⟨_,m,d⟩ := Odometer.first_spec (hit x s.r) (u+2)
  by_cases e : Odometer.first (hit x s.r) (u+2)<s.gap
  · have z := d ((arrival h (by omega)).trans (by simp [Nat.ne_of_lt e]))
    omega
  by_cases e : Odometer.first (hit x s.r) (u+2)=s.gap
  · exact e
  rw [m _ (by omega)] at p
  contradiction

theorem Engine.selected (h : Engine x n p s) (r : Nat) (g : radius n s≤r) :
    locate x r=s.r ∧ delay x r=s.gap := by
  obtain ⟨a,b⟩ := h.coordinates r g
  have d : locate x r=s.r := by
    rw [locate,a,b]
    exact h.low.select h.valid _ (by unfold State.time;omega)
  rw [delay,a,b,d]
  exact ⟨rfl,h.low.read h.valid⟩

theorem Engine.parsed (h : Engine x n p s) (r : Nat) (g : radius n s≤r) :
    decode x r=s := by
  obtain ⟨a,b⟩ := h.selected r g
  have k := (h.coordinates r g).1
  have u : (s.time-3818*s.r)/46=s.v := by unfold State.time;omega
  have v : s.v+s.gap=s.u := by have := h.valid.order;unfold State.gap;omega
  rw [decode,a,k,b,u,v]

end Rule30.HeadEquity
