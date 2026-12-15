import Rule30.ForwardLocalPhysical

/-!
Time accounting for the moving pairs. In a probe from a to b
there are exactly b.lag − a.lag left moves. Every remaining
physical tick follows the right ray and contributes to the strobe
phase. The receiver has no access to a or b as numbers.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (panel data code budget launch)
open Queue.Echo (rows)
open CTS (Program)
open Pulse (Word)
open ForwardTandem (Aligned Cursor)
open ForwardBounce (Desk Follows AtLevel start coast)

def now (d : Nat) (a : Desk) := budget d a.time+a.lag

theorem total (d : Nat) (a : Desk) (O : Nat) :
    budget d O+now d a=budget d (O+a.time)+a.lag := by
  rw [now,ForwardDuet.times,Nat.add_assoc]

theorem rate (d v t : Nat) : budget d (v*t)=v*budget d t := by
  rw [budget,budget]
  ac_rfl

theorem less (d : Nat) {u v : Nat} (e : u<v) : budget d u<budget d v :=
  Nat.mul_lt_mul_of_pos_left e (by
    unfold Tally.period HeadBoundary.power
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (by decide))

theorem inject (d : Nat) {u v : Nat} (e : budget d u=budget d v) : u=v := by
  by_cases a : u<v
  · have := less d a;omega
  by_cases a : v<u
  · have := less d a;omega
  omega

theorem within (d : Nat) {u v : Nat} (e : u≤v) : budget d u≤budget d v :=
  Nat.mul_le_mul_left _ e

variable {O d i j : Nat} {a b : Desk}

theorem travel (f : probe d a b i) :
    a.lag≤b.lag ∧ a.time<b.time ∧
    now d a+(b.lag-a.lag)+budget d (b.time-a.time)=now d b := by
  obtain ⟨h,_,_,n,_,g,p,rfl,_⟩ := f
  have k := g.count
  have z : 0<n := by cases p <;> omega
  simp only [now,ForwardDuet.times,Nat.add_sub_cancel_left]
  omega

theorem ahead (f : probe d a b i) : now d a<now d b := by
  obtain ⟨g,h,_⟩ := travel f
  have := less d h
  unfold now
  omega

structure Fast (O d : Nat) (Ready : Desk → Prop) extends Follows O d (probe d) Ready where
  early : ∀ {a b k j}, Ready a → AtLevel (O+a.time) j → probe d a b k →
    b.lag<budget d (2^j)

theorem equipped (p : Program) (w : Word) :
    let d := (data p).length
    let x := (code p).row w
    let on := Live p (rows d x) (launch 0 w)
    Fast (launch 0 w) d on ∧ on (start d x) := by
  obtain ⟨f,g⟩ := installed p w
  refine ⟨⟨f,?_⟩,g⟩
  rintro ⟨t,x,n⟩ b k j ⟨r,l,y,v⟩ ⟨m,e⟩ a
  dsimp only at l y v e
  subst x
  obtain rfl := (probe_unique a (search l y e)).1
  change lag ⟨t,r⟩<budget (data p).length (2^j)
  by_cases z : budget (data p).length (2^j)≤lag ⟨t,r⟩
  · have i := ForwardDuet.soon l z
    rw [l.new e] at i
    contradiction
  omega

theorem Fast.prompt {Ready : Desk → Prop} (f : Fast O d Ready) (g : Ready a)
    (u : AtLevel (O+a.time) j) : a.lag<budget d (2^j) := by
  obtain ⟨_,k,_⟩ := f.obtainNext g u
  exact Nat.lt_of_le_of_lt (travel k).1 (f.early g u k)

end Rule30.ForwardLocal
