import Rule30.CompassGrowthCounterRaceStoreWall

/-!
Recover the refill cursor and the current remainder from the last
Y-zero write. The search is over the inverted suffix of a single
present row. The crop width bounds the search on malformed rows.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def seek (f : Nat → Bool) : Nat → Nat → Nat
  | 0,k => k
  | n+1,k => if f k then k else seek f n (k+1)

theorem found {f : Nat → Bool} {n k v : Nat} (l : k≤v) (u : v≤k+n)
    (hit : f v=true) (miss : ∀ j,k≤j → j<v → f j=false) : seek f n k=v := by
  induction n generalizing k with
  | zero => rw [seek];omega
  | succ n ih =>
    by_cases b : k=v
    · subst k;rw [seek,hit,if_pos rfl]
    rw [seek,miss k (by omega) (by omega),if_neg (by decide)]
    exact ih (by omega) (by omega) fun j e => miss j (by omega)

def dist (y i : Nat) := 26-y%13+13*i
def scan (w : Row) (b : Int) (d : Nat) := !bitAt w b (11*d-1)
def locate (w : Row) (b : Int) := seek (scan w b) b.toNat 1
def cursor (w : Row) (b : Int) := (locate w b-14)/13
def digit (w : Row) (b : Int) := phase (26+13*cursor w b-locate w b)

variable {p s m y i : Nat} {prev : Option (Fin 13)} {z : Row}

theorem near (a : Pass p s m y prev z) (i : Nat) :
    scan (run z (date p m y i)) (edge p+↑(date p m y i)) (dist y i)=true := by
  have e : visit p (m+y)+1+(11*dist y i-1)=date p m y i := by
    unfold dist date visit refill
    omega
  rw [scan,bitAt,read a.high e,a.marker];rfl

theorem far (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) (k : Nat) (l : 1≤k) (u : k<dist y i) :
    scan (run z (date p m y i)) (edge p+↑(date p m y i)) k=false := by
  let n := refill m y+13*i-k
  have g : m+y<n := by unfold dist at u;dsimp [n,refill];omega
  have b : n<restart m y+y/13 := by dsimp [n,restart,lastX];omega
  have f : visit p n+1+(11*k-1)=date p m y i := by
    dsimp [n,date,visit] at *
    omega
  rw [scan,bitAt,read a.high f,(a.next h q).stage.zero (by unfold finish visit;omega)
    (by omega),decide_eq_true (by omega)]
  rfl

theorem find (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) :
    locate (run z (date p m y i)) (edge p+↑(date p m y i))=dist y i := by
  exact found (by unfold dist;omega) (by unfold dist edge head date visit refill;omega)
    (near a i) (far a h q e)

theorem atCursor (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) :
    cursor (run z (date p m y i)) (edge p+↑(date p m y i))=i := by
  rw [cursor,find a h q e,dist]
  omega

theorem atDigit (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) :
    digit (run z (date p m y i)) (edge p+↑(date p m y i))=phase y := by
  rw [digit,atCursor a h q e,find a h q e,dist]
  apply Fin.ext
  dsimp [phase];omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
