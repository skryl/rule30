import Rule30.CompassGrowthCounterStop

/-!
The first transfer launches at 2(Y+1) periods.
Later Y launches add four to preserve the auxiliary digit.
The two input classes have exact stopping and silence bounds.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
open Ruler (frame add)

variable (q : Track) (y : Nat)

def launch (j : Nat) (out : Bool) := 2*(y+2*j+1)+out.toNat

def time : Visit → Nat
  | .move j o s => q.period 0*launch y j o+s
  | .stop => q.period 0*launch y 0 false+q.finish 0+1

def row (p : Visit) := frame q.d.tape.e.seed (time q y p)
def cost (p : Visit) := time q y (next q y p)-time q y p

def delay (out low flag : Bool) :=
  if flag then
    if out then 3*q.period 0+q.start 0-q.finish 0
    else if low then 1 else q.period 0+q.start 0-q.finish 0
  else 1

theorem duration {j s : Nat} {o : Bool} (h : Valid q y (.move j o s)) :
    0<cost q y (.move j o s) ∧ cost q y (.move j o s)=
      delay q o (odd y) (decide (s=q.finish 0)) := by
  have a := q.bounds 0
  rw [cost,next]
  split
  · rename_i e
    subst s
    cases o
    · cases b : odd y
      · have t : launch y j true=launch y j false+1 := by simp [launch]
        simp [cost,time,b,delay,t,Nat.mul_succ]
        omega
      have t : j=0 := (h.2.2 b).1
      simp [t,time,b,delay];omega
    have t : launch y (j+1) false=launch y j true+3 := by simp [launch];omega
    simp [time,t,delay,Nat.mul_add]
    omega
  rename_i e
  simp [time,e,delay];omega

theorem advance {p : Visit} (h : Valid q y p) (a : Active p) :
    0<cost q y p ∧ time q y p+cost q y p=time q y (next q y p) ∧
      frame (row q y p) (cost q y p)=row q y (next q y p) := by
  have g : 0<cost q y p := by
    cases p with
    | move j o s => exact (duration q y h).1
    | stop => cases a
  have e : time q y p+cost q y p=time q y (next q y p) :=
    Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_sub_pos g))
  exact ⟨g,e,by rw [row,←add,e,row]⟩

theorem time_bound {p : Visit} (h : Valid q y p) (b : odd y=true) :
    time q y p≤time q y .stop := by
  cases p with
  | stop => exact Nat.le_refl _
  | move j o s =>
    obtain ⟨_,a,c⟩ := h
    obtain ⟨u,v⟩ := c b
    rw [u,v,time,time];omega

theorem stop_time (x : Nat) (e : q.n=x+y) :
    time q y .stop=time q y (beginAt q x)+2*y+1 := by
  have a := q.size 0
  rw [time,beginAt,time];omega

theorem ends (x : Nat) (e : q.n=x+y) (b : odd y=true) :
    iterateSource (next q y) (beginAt q x) (2*y+1)=.stop := by
  have slide (s k : Nat) (g : s+k=q.finish 0) :
      iterateSource (next q y) (.move 0 false s) (k+1)=.stop := by
    induction k generalizing s with
    | zero =>
      simp [iterateSource,next,show s=q.finish 0 by omega,b]
    | succ k ih =>
      rw [iterateSource,next,if_neg (by omega)]
      exact ih _ (by omega)
  exact slide _ _ (by have := q.size 0;omega)

theorem forever (x : Nat) (e : q.n=x+y) (b : odd y=false) (k : Nat) :
    Active (iterateSource (next q y) (beginAt q x) k) := by
  have v {p : Visit} (h : Valid q y p) (m : Nat) :
      Valid q y (iterateSource (next q y) p m) := by
    induction m generalizing p with
    | zero => exact h
    | succ m ih => exact ih (fresh q y h)
  have a := v (installed q y x e).1 k
  cases r : iterateSource (next q y) (beginAt q x) k with
  | move j o s => trivial
  | stop => rw [r] at a;exact Bool.noConfusion (b.symm.trans a)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
