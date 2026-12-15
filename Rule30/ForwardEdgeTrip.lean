import Rule30.ForwardEdgePhysical

/-!
Each trip is determined by a pair of successive pulses and the
first origin return. In an interval of four rear units the walker
loses ten, eleven or twenty-four site fractions per tick relative
to its cruising speed. No distance or clock comparison is needed.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data budget)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program)
open ForwardBounce (scale)
open ForwardLocal (Steps steps Home)

def Trip (d : Nat) (z : Port) (j : Nat) (v w : Int) (t u : Nat) :=
  ∃ a b x y, Signal d z j a ∧ Signal d z (j+1) b ∧ t<a ∧ a<b ∧
    Steps v 0 (a-t) x ∧ Steps w x (b-a) y ∧ Home v b y u

def speed (b : Bool) : Int := if b then -9 else -8

variable {d O j t u r a b n : Nat} {v w : Int}
  {p : Program} {z : Port} {e : Edge} {q : Word}

theorem Trip.unique (f : Trip d z j v w t u) (g : Trip d z j v w t r) : u=r := by
  obtain ⟨_,_,_,_,m,o,_,_,i,k,l⟩ := f
  obtain ⟨_,_,_,_,m',o',_,_,i',k',l'⟩ := g
  obtain rfl := m.unique m'
  obtain rfl := o.unique o'
  obtain rfl := i.exact.trans i'.exact.symm
  obtain rfl := k.exact.trans k'.exact.symm
  exact l.unique l'

theorem Trip.forward (f : Trip d z j v w t u) : t<u := by
  have h {x : Int} {s r} (g : Home v s x r) : s≤r := by
    induction g with
    | stop => exact Nat.le_refl _
    | tick _ _ ih => omega
  obtain ⟨_,_,_,_,_,_,m,o,_,_,l⟩ := f
  exact Nat.lt_of_lt_of_le (Nat.lt_trans m o) (h l)

private theorem home {x : Int} (e : v=1 ∨ v=2) (g : t≤u)
    (f : x+v*((u:Int)-t)=0) : Home v t x u := by
  induction m : u-t generalizing t x with
  | zero =>
    have l : u=t := by omega
    subst u
    simp at f
    subst x
    exact .stop
  | succ m ih =>
    apply Home.tick
    · rcases e with rfl|rfl <;> omega
    exact ih (by omega) (by rcases e with rfl|rfl <;> omega) (by omega)

theorem trip (m : Signal d z j a) (o : Signal d z (j+1) b) (e : v=1 ∨ v=2)
    (i : t<a) (k : a<b) (l : b≤u)
    (h : v*((u:Int)-t)=(v-w)*((b:Int)-a)) : Trip d z j v w t u := by
  refine ⟨a,b,_,_,m,o,i,k,steps _ _ _,steps _ _ _,home e l ?_⟩
  rw [Int.ofNat_sub (Nat.le_of_lt i),Int.ofNat_sub (Nat.le_of_lt k)]
  rw [Int.mul_sub,Int.sub_mul,Int.mul_sub,Int.mul_sub] at h
  rw [Int.mul_sub,Int.mul_sub,Int.mul_sub]
  omega

theorem Track.trips (g : Track p O e n q) (c : Bool)
    (i : 16*budget (data p).length (scale n q)<budget (data p).length O+t)
    (k : budget (data p).length O+t<20*budget (data p).length (scale n q))
    (l : u=t+gain c*budget (data p).length (scale n q))
    (h : r=u+96*budget (data p).length (scale n q)) :
    Trip (data p).length e.port (rise e.mode) 2 (speed c) t u ∧
      Trip (data p).length e.port (rise e.mode+5) 1 (-23) u r := by
  have j := g.early
  obtain ⟨a,m,x⟩ := g.signal 0
  obtain ⟨b,o,y⟩ := g.signal 1
  obtain ⟨a',m',x'⟩ := g.signal 5
  obtain ⟨b',o',y'⟩ := g.signal 6
  constructor
  · refine trip m o (.inr rfl) (by omega) (by omega) ?_ ?_
    · cases c <;> simp [gain] at l <;> omega
    cases c <;> simp [speed,gain] at l ⊢ <;> omega
  refine trip m' o' (.inl rfl) ?_ (by omega) (by omega) (by omega)
  cases c <;> simp [gain] at l <;> omega

end Rule30.ForwardEdge
