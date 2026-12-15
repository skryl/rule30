import Rule30.WatchHeadSirenPath

/-! A mounted Queue appends and tests a Siren word on the same
uninterrupted physical row. Each read still uses one actual cell
at the first subsequent clearance. Only the old phase reference can
change below the installation cut. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
namespace Mount
variable {p : Program} {w : Word} (m : Mount p w)

def Next (n k r : Nat) := (panel p).First (m.deck.row n) (m.panelOf.clear k) r

def sensor (k t : Nat) :=
  m.panelOf.read k (m.deck.row t)

def time {p : Program} (n : Nat) := (panel p).P*n

def site (k n : Nat) := m.d+m.deck.tap k+↑(time (p:=p) n)

theorem raw (k t : Nat) :
    m.sensor k t=
      (run m.x (time (p:=p) t) (m.site k t) ^^ datum m.deck (m.deck.tap k)) := by
  rw [sensor,m.panelOf.polarity rfl,panelOf,sameTap,m.strobe]
  rfl

theorem original (k t : Nat) (h : k≤m.k) :
    m.sensor k t=run m.x (time (p:=p) t) (m.site k t) := by
  rw [raw]
  have a : m.deck.tap k=(panel p).tap k := m.deck.early k h
  have b : (panel p).tap m.k≤(panel p).tap k := by
    rcases Nat.eq_or_lt_of_le h with e|e
    · rw [e];exact Int.le_refl _
    exact Int.le_of_lt ((panel p).decreasing e)
  have c : datum m.deck (m.deck.tap k)=false := by
    rw [a,zeroBand m.deck _ b];exact (panel p).starts _
  rw [c,Bool.xor_false]

theorem uniqueNext {n k i j : Nat} (a : m.Next n k i) (b : m.Next n k j) : i=j :=
  (panel p).firstUnique a b

theorem fresh {n j : Nat} {u v : Word}
    (a : m.deck.row n=m.panelOf.deck j (u++v)) :
    let k := limit j u+4
    let r := 2^k*(body v/16+1)-launch j (u++v)
    m.Next n k r ∧ m.sensor k (n+r)=decide (body v/16%2=0) := by
  let k := limit j u+4
  let t := launch j (u++v)
  let z := body v/16
  let r := 2^k*(z+1)-t
  have b := range j u
  have h := Siren.between (limit j u) (launch j u) (body v) b.1 b.2 (twice v)
  have f : t=launch j u+2^(limit j u)*body v := by unfold t;rw [added,Nat.add_comm]
  rw [←f] at h
  have g : 2^k*z<t ∧ t<2^k*(z+1) := h
  have l (d : Nat) : (panel p).after (m.deck.row n) d=m.panelOf.row (t+d) := by
    rw [a,m.panelOf.add];rfl
  have e : t+r=2^k*(z+1) := Nat.add_sub_of_le (Nat.le_of_lt g.2)
  change m.Next n k r ∧ m.sensor k (n+r)=decide (z%2=0)
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · rw [l,e,m.panelOf.reset,show m.panelOf.E=0 from rfl,Nat.zero_add]
    exact Nat.dvd_mul_right ..
  · intro d a b
    rw [l,Bool.eq_false_iff,Ne,m.panelOf.reset,show m.panelOf.E=0 from rfl,Nat.zero_add]
    rintro ⟨y,u⟩
    have v : z<y := Nat.lt_of_mul_lt_mul_left (by omega : 2^k*z<2^k*y)
    have w : y<z+1 := Nat.lt_of_mul_lt_mul_left (by omega : 2^k*y<2^k*(z+1))
    omega
  rw [sensor,m.deck.add]
  change m.panelOf.read k ((panel p).after (m.deck.row n) r)=_
  rw [l,e,m.panelOf.active _ _ (z+1) (Nat.zero_add _),Bool.eq_iff_iff,
    decide_eq_true_eq,decide_eq_true_eq]
  omega

end Mount

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
