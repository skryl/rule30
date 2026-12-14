import Rule30.RecurrentCoupleTrace

/-!
Loading an arbitrary finite table by setting two raw sites per
record. All other cells depend only on the chosen length. Both
exterior phases are fixed, including when the table grows.
-/
namespace Rule30.Recurrent.Couple

theorem Live.left {y : Row} (a : Live y false) (j : Int) (hi : j < -278) :
    y j = tail j := by
  obtain ⟨x,g,e,h,u,rfl⟩ := a
  change mark (run x 3) 72 e (j+3) = run ground 3 (j+3)
  rw [outside _ _ _ _ (by omega)]
  apply light_cone
  intro i _ hi
  exact u.base i (by omega)

theorem even (n : Nat) : route (2*n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,route,route,ih];rfl

def loaded (n : Nat) (d : Nat → Pair) :=
  localRow (replace (panel quiet (2*n)) (2*n) d) (2*n)

def displacement (n : Nat) := base sparse (2*n)
def spot (n i : Nat) := location i + displacement n
def receiver (n i : Nat) := far i + displacement n

def timeAt (n : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => timeAt n r + delay (2*n+r)

theorem relabel (x : Row) (n : Nat) (j : Int) :
    localRow x (2*n) (j+displacement n) = x j := by
  rw [localRow,zoom,displacement,Int.add_sub_cancel]

theorem spots (x : Row) (n i : Nat) :
    pair (localRow x (2*n)) (spot n i) = record x i := by
  rw [pair,spot,relabel _ n,
    show location i+displacement n+1=location i+1+displacement n by omega,
    relabel _ n,address]

theorem program (n i : Nat) (le : i ≤ 2*n) (d : Nat → Pair) :
    pair (loaded n d) (spot n i) = d i := by
  rw [loaded,spots,read_replace _ _ _ le]

theorem static (n : Nat) (d f : Nat → Pair) (j : Int)
    (free : ∀ i ≤ 2*n, j ≠ spot n i ∧ j ≠ spot n i+1) :
    loaded n d j = loaded n f j := by
  have away : ∀ i < 2*n+1,
      j-displacement n ≠ location i ∧ j-displacement n ≠ location i+1 := by
    intro i hi
    have := free i (by omega)
    unfold spot at this
    omega
  unfold displacement at away
  unfold loaded localRow zoom replace
  rw [only _ _ _ _ away,only _ _ _ _ away]

theorem left (n : Nat) (d : Nat → Pair) (j : Int) (lo : j < -278) :
    loaded n d j = tail j := by
  have h := ((operated quiet (2*n)).replaced d).active
  rw [even] at h
  obtain ⟨z,u,v⟩ := h
  exact (v j (by omega)).trans (u.left j lo)

theorem right (n : Nat) (d : Nat → Pair) (j : Int) (hi : 864+displacement n ≤ j) :
    loaded n d j = false := by
  exact ((operated quiet (2*n)).replaced d).blank
    (j-displacement n) (by omega)

theorem run_many (x : Row) (n r : Nat) :
    Ruler.frame x (timeAt n r) = advanceMany x (2*n) r := by
  induction r with
  | zero => rw [timeAt,Ruler.origin,advanceMany]
  | succ r ih => rw [timeAt,Ruler.add,ih,advanceMany,wait]

theorem shift (x : Row) (n r : Nat) :
    Ruler.frame (localRow x (2*n)) (timeAt n r) = localRow (advanceMany x (2*n) r) (2*n) := by
  funext i
  unfold localRow zoom
  rw [Line.translated_right,run_many]

theorem reports (n : Nat) (d : Nat → Pair) (r i : Nat) (v : Pair)
    (le : i ≤ 2*n+r)
    (seen : record (advanceMany (replace (panel quiet (2*n)) (2*n) d) (2*n) r) i = v) :
    let y := Ruler.frame (loaded n d) (timeAt n r)
    pair y (spot n i) = v ∧ Ruler.frame y 37 (receiver n i) = !(law v) := by
  have h := ((((operated quiet (2*n)).replaced d).later r).read i le).2
  dsimp only [loaded]
  rw [shift,spots,seen,receiver,localRow]
  unfold zoom
  rw [Line.translated_right,displacement,Int.add_sub_cancel]
  rw [seen] at h
  exact ⟨rfl,h⟩

theorem retained (n : Nat) (d : Nat → Pair) (r i : Nat) (le : i ≤ 2*n) :
    let y := Ruler.frame (loaded n d) (timeAt n r)
    pair y (spot n i) = d i ∧ Ruler.frame y 37 (receiver n i) = !(law (d i)) := by
  apply reports _ _ _ _ _ (by omega)
  rw [((operated quiet _).replaced d).survives _ _ le,read_replace _ _ _ le]

theorem appended (n : Nat) (d : Nat → Pair) (r k : Nat) (le : k ≤ r) :
    let y := Ruler.frame (loaded n d) (timeAt n r)
    let v := state (d (2*n)) k
    pair y (spot n (2*n+k)) = v ∧
    Ruler.frame y 37 (receiver n (2*n+k)) = !(law v) := by
  apply reports _ _ _ _ _ (by omega)
  rw [((operated quiet _).replaced d).new _ _ le,read_replace _ _ _ (Nat.le_refl _)]

end Rule30.Recurrent.Couple
