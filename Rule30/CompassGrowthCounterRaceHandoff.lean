import Rule30.CompassGrowthCounterRaceVisits

/-!
Every reached refill leaves a literal interval between the two
fronts. Its endpoints give back the two amounts, using only the
fixed scale and the remaining program. The program is never restarted.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Series

theorem lead_append (xs ys : List Nat) : lead (xs++ys)=lead xs+lead ys := by
  induction xs with
  | nil => simp [lead]
  | cons x xs ih => rw [List.cons_append,lead,lead,ih];omega

theorem sum_append (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih];omega

def index (pre : List Nat) (n x : Nat) :=
  2*(x+pre.sum)+pre.length+1+pre.sum+n

def pairAt (pre : List Nat) (n : Nat) (post : List Nat) (x : Nat) :=
  lead pre+Layer.fee n+stride (pre++n::post)*(x+pre.sum)

def orbit (ns : List Nat) (x y j : Nat) :=
  iterateSource (Two.step (controller ns).table) (state ns x y) j

theorem handoff (pre : List Nat) (n : Nat) (post : List Nat) (x y : Nat) (h : x+pre.sum≤y) :
    let ns := pre++n::post
    let i := pairAt pre n post x
    let c := orbit ns x y (index pre n x)
    let z := run ((code ns).row (Growth.input x y)) (286*i)
    c.x=n ∧ c.y=y-(x+pre.sum) ∧ (controller ns).simulation.Rel c z ∧
      Span z 12 (-44-286*↑(lead post+stride ns*(n+post.sum)))
        (14+143*↑(lead post+stride ns*(y-(x+pre.sum)))) := by
  let ns := pre++n::post
  let s := stride ns
  let i := pairAt pre n post x
  have v := advance s pre n post (Nat.lt_succ_self _) (left ns x) (right ns y)
    0 x y (by simp [left,ns,s]) (by simp [right,ns,s]) h
  rw [Nat.zero_add] at v
  dsimp only
  rw [encoded]
  refine ⟨v.1,v.2.1,v.2.2,?_⟩
  have f : lead ns=lead pre+lead post+Layer.fee n := by
    rw [show ns=pre++n::post by rfl,lead_append,lead];omega
  have g : ns.sum=pre.sum+(n+post.sum) := by
    rw [show ns=pre++n::post by rfl,sum_append,List.sum_cons]
  have e : i=lead pre+Layer.fee n+s*(x+pre.sum) := rfl
  have l : left ns x=i+(lead post+s*(n+post.sum)) := by
    change lead ns+s*(x+ns.sum)=_
    rw [g,f,e,show x+(pre.sum+(n+post.sum))=x+pre.sum+(n+post.sum) by omega,
      Nat.mul_add s (x+pre.sum)]
    omega
  have r : right ns y=i+(lead post+s*(y-(x+pre.sum))) := by
    change lead ns+s*y=_
    rw [f,e,Nat.mul_sub]
    have w := Nat.mul_le_mul_left s h
    omega
  have b := frontY (x:=left ns x) (y:=right ns y) (i:=i) (by omega) (by omega)
  rw [show left ns x-i=lead post+s*(n+post.sum) by omega,
    show right ns y-i=lead post+s*(y-(x+pre.sum)) by omega] at b
  exact b

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Series
