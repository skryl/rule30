import Rule30.CompassGrowthCounterRaceInterlockPatch

/-!
A single eleven-cell patch jointly controls the raw Y zero and
stop pins, the immediately following INC X write, the first
stationary alarm and a much later debit. Earlier visits are
unchanged, including the entire suffix used for X.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
open Stop (detector)

variable {p s m y k i j : Nat} {r : Option (Fin 13)} {z : Row} {cap : Int}

def armed (z : Row) (p m k : Nat) := patch z (time p (m+k))

theorem unchanged (z : Row) (p m k : Nat) {t : Nat} (l : t+2≤visit p (m+k))
    (j : Int) (u : 4≤j) : run (armed z p m k) t j=run z t j :=
  pre _ _ _ _ (by have := sync p (m+k);omega)

theorem changed (a : Pass p s m y r z) (e : k<y) :
    let w := run (armed z p m k) (visit p (m+k))
    w 4=true ∧ w 5=true ∧ w 6=false ∧ w 7=true := by
  have b := (put z (time p (m+k))).pins (clear a e)
  rw [←run_add,sync] at b
  have o := ordinary a e
  exact ⟨b.1,b.2,(pre _ _ _ _ (by have := sync p (m+k);omega)).trans o.2.2.1,
    (pre _ _ _ _ (by have := sync p (m+k);omega)).trans o.2.2.2⟩

theorem branch (a : Pass p s m y r z) (e : k<y) (v : (k+1)%13=0) :
    let old := run z (visit p (m+k))
    let new := run (armed z p m k) (visit p (m+k))
    fromDrain p y k old=extra p y k ∧ fromDrain p y k new=done p (k/13) 0 ∧
    step old 6=true ∧ step new 6=false := by
  obtain ⟨_,b,c,d⟩ := ordinary a e
  obtain ⟨f,g,h,w⟩ := changed a e
  have x : k≠0 := by omega
  have l (z : Row) : step z 6=localRule (z 5) (z 6) (z 7) := rfl
  have u (z : Row) : step z 5=localRule (z 4) (z 5) (z 6) := rfl
  dsimp only
  rw [fromDrain,fromDrain,zero,zero,l,b,c,d,l,g,h,w,stop,stop,u,u,f,g,h,
    if_pos v,if_neg x]
  simp [x,localRule]

def index (y i j : Nat) := 13*(y/13-i-j)-1

theorem positioned (e : i+j<y/13) :
    index y i j<y ∧ (index y i j+1)%13=0 := by unfold index;omega

theorem write (e : i+j<y/13) (p m : Nat) :
    visit p (m+index y i j)+1=Store.put p m y i j := by
  unfold Store.put index
  rw [show m+(13*(y/13-i-j)-1)=m+13*(y/13-i-j)-1 by omega]

theorem ray (a : Pass p s m y r z) (e : i+j<y/13) :
    Rightmost (run (armed z p m (index y i j)) (date p m y i))
      (run z (date p m y i)) (6+↑(age i j)) := by
  have f := (difference z (time p (m+index y i j))).after (date p m y i)
  rw [show (-9:Int)-↑(time p (m+index y i j))+↑(date p m y i)=6+↑(age i j) by
    have q := sync p (m+index y i j)
    have h := write e p m
    have u := age_eq a.stage.room.1 p (Nat.le_of_lt e)
    omega] at f
  exact f

theorem reject (a : Pass p s m y r z) (e : i+j<y/13) (g : edge p+↑(date p m y i)≤cap) :
    debit p (run (armed z p m (index y i j)) (date p m y i)) cap=false := by
  apply rejected a (Nat.le_of_lt e) g
  intro n u
  have f := ray a e
  have b := Store.front a (Nat.le_of_lt e)
  by_cases l : n=6+↑(age i j)
  · subst n
    exact (by decide : ∀ x y v : Bool,x≠v → y≠v → x=y) _ _ _ f.1 b.1
  exact (f.2 n (by omega)).trans (b.2 n (by omega)).symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
