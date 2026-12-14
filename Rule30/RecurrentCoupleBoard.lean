import Rule30.RecurrentCoupleShield

/-!
An archived record retains both bits and its local nonlinear reader.
Every reader reports at delay 37, on the same physical row.
-/
namespace Rule30.Recurrent.Couple

def Near (x z : Row) := ∀ j : Int, 0 ≤ j → j ≤ 100 → x j = z j
def Readable (x : Row) (w : Bool) := ∃ z, Live z w ∧ Near x z
def location (i : Nat) := slot (route i)-base sparse i
def far (i : Nat) := readout (route i)-base sparse i
def early (i : Nat) := 38-base sparse i
def localRow (x : Row) (i : Nat) := zoom x sparse i
def record (x : Row) (i : Nat) := stored (localRow x i) (route i)

structure Archive (x : Row) (n : Nat) : Prop where
  blank : Line.Blank x
  active : Shield (localRow x n) (route n)
  old : ∀ i ≤ n, Readable (localRow x i) (route i)

variable {x y z : Row} {w : Bool} {n : Nat}

theorem Shield.readable (h : Shield x w) : Readable x w := by
  obtain ⟨z,u,c⟩ := h
  exact ⟨_,u,fun i _ hi => c i (by omega)⟩

theorem Near.stored (a : Near x z) (w : Bool) :
    stored x w = stored z w := by
  have := slot_bounds w
  rw [Couple.stored,Couple.stored,pair,pair,
    a _ (by omega) (by omega),a _ (by omega) (by omega)]

theorem Readable.marked (a : Readable x w) (e : Pair) : Readable (mark x (slot w) e) w := by
  obtain ⟨z,u,c⟩ := a
  exact ⟨_,u.marked e,fun i lo hi => mark_eq (c i lo hi) e⟩

theorem Readable.read (a : Readable x w) :
    Ruler.frame x (24-stage w) 38 = law (stored x w) := by
  obtain ⟨z,u,c⟩ := a
  have eq := u.read false
  rw [Bool.xor_false] at eq
  rw [c.stored,← eq]
  change run x _ _ = run z (24-stage w) _
  apply light_cone
  intro j lo hi
  exact c _ (by omega) (by omega)

theorem read_bounds (w : Bool) : 11 ≤ readout w ∧ readout w ≤ 16 := by cases w <;> decide

theorem Readable.report (a : Readable x w) :
    Ruler.frame x 37 (readout w) = !(law (stored x w)) := by
  obtain ⟨z,u,c⟩ := a
  have := read_bounds w
  rw [c.stored,← u.alarm]
  unfold Ruler.frame
  apply light_cone
  intro j lo hi
  exact c _ (by omega) (by omega)

theorem address (x : Row) (i : Nat) :
    record x i = (x (location i),x (location i+1)) := by
  unfold record stored pair localRow zoom location
  rw [show slot (route i)+1-base sparse i=slot (route i)-base sparse i+1 by omega]

theorem Archive.read (a : Archive x n) (i : Nat) (le : i ≤ n) :
    Ruler.frame x (24-stage (route i)) (early i) = law (record x i) ∧
    Ruler.frame x 37 (far i) = !(law (record x i)) := by
  have u := (a.old i le).read
  have v := (a.old i le).report
  unfold localRow zoom at u v
  rw [Line.translated_right] at u v
  exact ⟨u,v⟩

theorem growth (i : Nat) : turns i + 128 ≤ turns (i+1) := by
  rw [turns,gap]
  omega

theorem distance {i j : Nat} (le : i ≤ j) : turns i ≤ turns j := by
  induction le with
  | refl => omega
  | @step j _ ih => change turns i ≤ turns (j+1);have := growth j;omega

theorem apart {i j : Nat} (lt : i < j) :
    base sparse i+2400 < base sparse j := by
  have a : turns (i+1) ≤ turns j := distance lt
  have b := growth i
  change 19*(turns i:Int)+2400 < 19*(turns j:Int)
  omega

def delay (n : Nat) := mult (route n)*Append.period (turns n)
def wait (x : Row) (n : Nat) := Ruler.frame x (delay n)

theorem Archive.region (a : Archive x n) (i : Nat) (le : i ≤ n) :
    Near (localRow (wait x n) i) (localRow x i) := by
  have := distance le
  intro j lo _
  change Ruler.frame x (_*Append.period (turns n)) (j-19*(turns i:Int)) = _
  exact Reread.fixed a.blank _ _ _ (by omega)

theorem arrival_time (n : Nat) :
    delay n = 13*sparse.gap n+stage (!(route n))-stage (route n) := by
  change _ = 13*gap (route n) (turns n)+_ - _
  rw [sync,Nat.add_sub_cancel_left]
  rfl

theorem arrives (x : Row) (n : Nat) :
    localRow (wait x n) (n+1) =
      advanceContact (localRow x n) (route n) false (sparse.gap n) := by
  rw [travel _ _ (sparse.good n)]
  funext j
  unfold localRow zoom wait
  rw [Line.translated_right,arrival_time]
  congr 1
  rw [base,base,sparse.add]
  omega

theorem Archive.step (a : Archive x n) :
    Archive (wait x n) (n+1) ∧ record (wait x n) (n+1) = source (law (record x n)) := by
  have h := a.active.next false (sparse.good n)
  rw [Bool.xor_false,← arrives,← route] at h
  refine ⟨⟨a.blank.future _,h.1.shield,?_⟩,h.2⟩
  intro i le
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · have u : i ≤ n := by omega
    obtain ⟨z,r,e⟩ := a.old i u
    exact ⟨_,r,fun j l f => (a.region i u j l f).trans (e j l f)⟩
  · subst i
    exact h.1.shield.readable

theorem Archive.keep (a : Archive x n) (i : Nat) (le : i ≤ n) :
    record (wait x n) i = record x i := (a.region i le).stored _

end Rule30.Recurrent.Couple
