import Rule30.CompassGrowthCounterRaceTravel

/-!
The actual source state and the actual Rule 30 row at every
intermediate refill. The theorem is conditional only on the
previous decrements having enough units of Y.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Series

def visit {s u w : Nat} (d : Device s u w) (a b x y j k r t : Nat) :=
  let c := iterateSource (Two.step d.table) ⟨d.startLabel,x,y⟩ j
  c.x=r ∧ c.y=t ∧ d.simulation.Rel c (run (seed a b) (286*k))

theorem beginAt {s u w : Nat} (d : Device s u w) (a b k r t : Nat)
    (l : a=k+u+s*(r+w)) (g : b=k+u+s*t) : visit d a b r t 0 k r t :=
  ⟨rfl,rfl,d.beginAt _ _ _ _ _ l g⟩

theorem peel {s u w : Nat} (d : Device s u w) (n : Nat) (p : u+Layer.fee n<s)
    {a b x y j k r t : Nat} (h : x≤y) (v : visit d a b n (y-x) j k r t) :
    visit (Layer.compose d n p) a b x y (2*x+1+n+j) k r t := by
  rw [visit]
  change (Layer.runTable d n (Layer.first d n x y) (2*x+1+n+j)).x=r ∧
    (Layer.runTable d n (Layer.first d n x y) (2*x+1+n+j)).y=t ∧
    Layer.Rel d n (Layer.runTable d n (Layer.first d n x y) (2*x+1+n+j)) _
  have q : Layer.runTable d n (Layer.first d n x y) (2*x+1+n+j)=
      Layer.lift d n (iterateSource (Two.step d.table) ⟨d.startLabel,n,y-x⟩ j) := by
    rw [Layer.runTable,Layer.join]
    change Layer.runTable d n (Layer.runTable d n _ _) _=_
    rw [Layer.travel d n _ _ h,Layer.runTail]
  rw [q]
  exact ⟨v.1,v.2.1,.tail _ _ v.2.2⟩

theorem advance (s : Nat) (pre : List Nat) (n : Nat) (post : List Nat)
    (p : lead (pre++n::post)<s) (a b i x y : Nat)
    (l : a=i+lead (pre++n::post)+s*(x+(pre++n::post).sum))
    (m : b=i+lead (pre++n::post)+s*y)
    (e : x+pre.sum≤y) :
    visit (build s (pre++n::post) p) a b x y
      (2*(x+pre.sum)+pre.length+1+pre.sum+n)
      (i+lead pre+Layer.fee n+s*(x+pre.sum)) n (y-(x+pre.sum)) := by
  induction pre generalizing i x y with
  | nil =>
    have g : lead post<s := by simp only [List.nil_append,lead] at p;omega
    simp only [List.nil_append,List.sum_nil,List.length_nil,lead,Nat.add_zero,
      List.sum_cons,Nat.mul_add] at l m e ⊢
    rw [build]
    apply peel (build s post g) n p (j:=0) e
    apply beginAt
    · rw [Nat.mul_add];omega
    rw [Nat.mul_sub]
    have q := Nat.mul_le_mul_left s e
    omega
  | cons v vs ih =>
    have g : lead (vs++n::post)<s := by simp only [List.cons_append,lead] at p;omega
    simp only [List.cons_append,List.sum_cons,List.length_cons,lead] at l m e ⊢
    have q : x≤y := by omega
    have u : s*(v+vs.sum)=s*v+s*vs.sum := Nat.mul_add s _ _
    have w : s*(x+(v+vs.sum))=s*x+s*(v+vs.sum) := Nat.mul_add s _ _
    have left' : a=(i+Layer.fee v+s*x)+lead (vs++n::post)+s*(v+(vs++n::post).sum) := by
      rw [Nat.mul_add s x] at l
      omega
    have right' : b=(i+Layer.fee v+s*x)+lead (vs++n::post)+s*(y-x) := by
      rw [Nat.mul_sub]
      have r := Nat.mul_le_mul_left s q
      omega
    have next := ih g (i+Layer.fee v+s*x) v (y-x) left' right' (by omega)
    rw [build,show 2*(x+(v+vs.sum))+(vs.length+1)+1+(v+vs.sum)+n=
      2*x+1+v+(2*(v+vs.sum)+vs.length+1+vs.sum+n) by omega,
      show i+(lead vs+Layer.fee v)+Layer.fee n+s*(x+(v+vs.sum))=
        i+Layer.fee v+s*x+lead vs+Layer.fee n+s*(v+vs.sum) by omega,
      show y-(x+(v+vs.sum))=y-x-(v+vs.sum) by omega]
    exact peel (build s _ g) v p q next

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Series
