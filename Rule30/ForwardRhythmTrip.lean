import Rule30.ForwardRhythmWriteBit

/-!
At every read boundary one front clock walker is at zero. During
a write it performs both origin trips while the other holds the
next front interval. The rear clock continues independently.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (budget data)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (scale)
open ForwardLocal (Steps steps Home)

def Trip (d : Nat) (z : Edge) (j : Nat) (v w : Int) (t u : Nat) :=
  ∃ a b x y, Signal d z j a ∧ Signal d z (j+1) b ∧ t<a ∧ a<b ∧
    Steps v 0 (a-t) x ∧ Steps w x (b-a) y ∧ Home v b y u

def outbound (b : Bool) : Int := if b then -15 else -14
def inbound (b : Bool) : Int := if b then -413 else -414

variable {d O j t u r a b n : Nat} {v w : Int} {p : Program} {z : Edge} {q : Word}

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

theorem trip (m : Signal d z j a) (o : Signal d z (j+1) b) (e : v≠0)
    (i : t<a) (k : a<b) (l : b≤u)
    (h : v*((u:Int)-t)=(v-w)*((b:Int)-a)) : Trip d z j v w t u := by
  refine ⟨a,b,_,_,m,o,i,k,steps _ _ _,steps _ _ _,returnTo e l ?_⟩
  rw [Int.ofNat_sub (Nat.le_of_lt i),Int.ofNat_sub (Nat.le_of_lt k)]
  rw [Int.mul_sub,Int.sub_mul,Int.mul_sub,Int.mul_sub] at h
  rw [Int.mul_sub,Int.mul_sub,Int.mul_sub]
  omega

theorem Track.trips (g : Track p O n q z) (c : Bool)
    (i : 128*budget (data p).length (scale n q)<budget (data p).length O+t)
    (k : budget (data p).length O+t<132*budget (data p).length (scale n q))
    (l : u=t+gain c*budget (data p).length (scale n q))
    (h : r=u+rest c*budget (data p).length (scale n q)) :
    Trip (data p).length z 0 2 (outbound c) t u ∧
      Trip (data p).length z 9 4 (inbound c) u r := by
  have j := g.early
  obtain ⟨a,m,x⟩ := g.signal 0
  obtain ⟨b,o,y⟩ := g.signal 1
  obtain ⟨a',m',x'⟩ := g.signal 9
  obtain ⟨b',o',y'⟩ := g.signal 10
  constructor
  · refine trip m o (by decide) (by omega) (by omega) ?_ ?_
    · cases c <;> simp [gain] at l <;> omega
    cases c <;> simp [outbound,gain] at l ⊢ <;> omega
  refine trip m' o' (by decide) ?_ (by omega) ?_ ?_
  · cases c <;> simp [gain] at l <;> omega
  · cases c <;> simp [rest] at h <;> omega
  cases c <;> simp [inbound,rest] at h ⊢ <;> omega

end Rule30.ForwardRhythm
