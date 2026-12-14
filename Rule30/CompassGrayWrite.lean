import Rule30.CompassGrayWire

/-!
A selected visit toggles its record, a passing visit keeps it.
The new value of the same cell is the next read up to a fixed
polarity at that address. All visits are on one ordinary orbit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Gray
open Tally (Board point due indexed)
open Ruler (frame add)

theorem following {n j : Nat} (v : j≤index n) :
    j≤index (n+2^j) ∧
      switch (n+2^j) j=(!switch n j) ∧
      (state (n+2^j)).record j=(state (n+1)).record j ∧
      ∀ k, 0<k → k<2^j → ¬j≤index (n+k) := by
  have d := (reached n j).mpr v
  have lo (k : Nat) (a : 0<k) (b : k<2^j) : ¬j≤index (n+k) := by
    rw [←reached,show n+k+1=n+1+k by omega,←Nat.dvd_add_iff_right d]
    intro h
    have := Nat.le_of_dvd a h
    omega
  obtain ⟨c,rfl⟩ := entry v
  rw [←Tally.increment]
  refine ⟨visits ..,?_,?_,lo⟩
  · rw [choice,choice]
    by_cases h : c%2=0
    · simp [h,show (c+1)%2≠0 by omega]
    simp [h,show (c+1)%2=0 by omega]
  rw [change,position,position,←show switch (point j c) j=decide (j=index (point j c)) from rfl,
    choice]
  by_cases h : c%2=0
  · simp [h,show (c+1)%2=1 by omega,show (c+1)/2=c/2 by omega]
  simp [h,show c%2=1 by omega,show (c+1)%2≠1 by omega]
  by_cases p : c/2%2=1
  · simp [p,show (c+1)/2%2≠1 by omega]
  simp [p,show (c+1)/2%2=1 by omega]

namespace Panel
variable (q : Panel)

def written (n j : Nat) := frame (q.rowAt n) (q.delayAt j)
def old (n j : Nat) := q.rowAt n (q.receiver j)
def result (n j : Nat) := q.written n j (q.receiver j)
def correction (n j : Nat) := q.bias j && q.rowAt n (q.selector j)
def remaining (n j : Nat) := q.laps n (2^j)-q.delayAt j

theorem action {n j : Nat} (v : j≤index n) :
    let x := q.rowAt n
    x (q.tap j)=switch n j ∧ x (q.selector j)=switch n j ∧
      q.result n j=(q.old n j ^^ x (q.selector j)) ∧
      (q.old n j ^^ q.correction n j)=(state n).record j ∧
      (q.result n j ^^ q.correction n j)=(state (n+1)).record j := by
  have w := q.line v
  have a : q.result n j=(q.old n j ^^ switch n j) := w.action
  refine ⟨q.address v,w.flag,by rw [a,w.flag],?_,?_⟩
  · rw [correction,w.flag,old,q.data v];simp
  rw [a,correction,w.flag,old,q.data v,change]
  exact (show ∀ a b c : Bool, (((a ^^ b) ^^ c) ^^ b)=(a ^^ c) by decide) _ _ _

theorem pairEdit {n j : Nat} (v : j≤index n) :
    let y := Pulse.Socket.replace (q.rowAt n) (q.selector j) (!switch n j)
    frame y (q.delayAt j) (q.receiver j)=(!q.result n j) := by
  have w := q.line v
  dsimp only
  rw [result,written,delayAt,w.changed,w.action]
  simp

theorem enough {n j : Nat} (v : j≤index n) : q.delayAt j<q.laps n (2^j) := by
  have d (m : Nat) : q.span n≤q.laps n (m+1) := by
    induction m with
    | zero => simp [Board.laps]
    | succ m ih => rw [Board.laps];omega
  have p := Nat.two_pow_pos j
  have u := d (2^j-1)
  rw [Nat.sub_add_cancel p] at u
  exact Nat.lt_of_lt_of_le (q.timely v).2 u

theorem resumes {n j : Nat} (v : j≤index n) :
    frame (q.written n j) (q.remaining n j)=q.rowAt (n+2^j) := by
  rw [written,remaining,←add,Nat.add_sub_of_le (Nat.le_of_lt (q.enough v)),rowAt,q.again]
  rfl

theorem handoff {n j : Nat} (v : j≤index n) :
    q.old (n+2^j) j=(q.result n j ^^ q.bias j) ∧
      (q.old (n+2^j) j ^^ q.correction (n+2^j) j)=(state (n+1)).record j := by
  obtain ⟨u,e,p,_⟩ := following v
  obtain ⟨_,_,_,_,a⟩ := q.action v
  have b := (q.action u).2.2.2.1
  rw [p] at b
  refine ⟨?_,b⟩
  rw [←a,correction,correction,(q.line u).flag,(q.line v).flag,e] at b
  exact (show ∀ s t x y : Bool, (s ^^ (x && !y))=(t ^^ (x && y)) → s=(t ^^ x)
    by decide) _ _ _ _ b

theorem change {n j : Nat} (v : j≤index n) (x : Row)
    (same : ∀ i>q.receiver j, x i=q.written n j i) :
    let r := q.receiver j
    let y := frame x (q.remaining n j)
    y r=(x r ^^ q.bias j) ∧ ∀ i>r, y i=q.rowAt (n+2^j) i := by
  have e : frame (q.written n j) (q.remaining n j) (q.receiver j)=
      (q.written n j (q.receiver j) ^^ q.bias j) := by
    rw [q.resumes v]
    exact (q.handoff v).1
  constructor
  · by_cases h : x (q.receiver j)=q.written n j (q.receiver j)
    · have t : ∀ i≥q.receiver j, x i=q.written n j i := by
        intro i hi
        by_cases z : i=q.receiver j
        · rwa [z]
        exact same i (by omega)
      rw [Ruler.same t _ _ (Int.le_refl _),e,h]
    have f := (Ruler.front (show Rightmost x (q.written n j) (q.receiver j) from ⟨h,same⟩)
      (q.remaining n j)).1
    rw [e] at f
    exact (show ∀ a b c d : Bool, a≠b → c≠(b ^^ d) → c=(a ^^ d) by decide) _ _ _ _ h f
  intro i hi
  rw [← q.resumes v]
  exact Ruler.same (a:=q.receiver j+1) (fun k l => same k (by omega)) _ _ (by omega)

end Panel
end Rule30.Rotor.Front.Pair.Compass.Gray
