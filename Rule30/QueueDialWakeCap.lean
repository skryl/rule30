import Rule30.QueueDialChaseTicks

/-! Testing a right-moving suffix does not require all its cells at the
same date. Any choice of delay for each successive ray gives the same
answer. A vertical read of the finite eastern part has one cell per
ordinary tick and a single equality flag. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
open Ruler (frame)
local notation "unitClock" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

def east (x y : Row) (i : Int) := ∀j≥i,x j=y j

theorem extend (x y : Row) (i : Int) (d : Nat) :
    east x y (i+1) ∧ frame x d i=frame y d i ↔ east x y i := by
  constructor
  · rintro ⟨h,e⟩ j g
    by_cases k : i=j
    · subst j
      apply Classical.byContradiction
      intro f
      exact (Ruler.front (show Rightmost x y i from ⟨f,fun j u => h j (by omega)⟩) d).1 e
    exact h j (by omega)
  exact fun h => ⟨fun j g => h j (by omega),Ruler.same h d _ (Int.le_refl _)⟩

def fold (x y : Row) (a : Int) (delay : Nat → Nat) : Nat → Bool
  | 0 => true
  | k+1 => fold x y a delay k &&
      (frame x (delay k) (a-↑k)==frame y (delay k) (a-↑k))

theorem sampled {x y : Row} {a : Int} (l : east x y (a+1)) (d : Nat → Nat) (n : Nat) :
    fold x y a d n=true ↔ east x y (a-↑n+1) := by
  induction n with
  | zero => simp [fold,l]
  | succ n ih =>
    rw [fold,Bool.and_eq_true,beq_iff_eq,ih,extend,show a-↑(n+1:Nat)+1=a-↑n by omega]

theorem restore {x y : Row} {a : Int} (l : east x y (a+1)) (d n : Nat) :
    fold x y a id n=true ↔ east (frame x d) (frame y d) (a-↑n+1) := by
  rw [sampled l,←sampled (d:=fun _ => d) l]
  have g := sampled (show east (frame x d) (frame y d) (a+1) from Ruler.same l _) (fun _ => 0) n
  rw [←g]
  have e : fold x y a (fun _ => d) n=fold (frame x d) (frame y d) a (fun _ => 0) n := by
    clear g
    induction n with
    | zero => rfl
    | succ n ih => rw [fold,fold,ih,Ruler.origin,Ruler.origin]
  rw [e]

variable (p : CTS.Program) (w : Word)

def size := (TrackOrigin.tag p w).length+2
def seedTime := 2*Gauge.scale p w

theorem fits : size p w≤seedTime p w := by
  have g := Nat.lt_two_pow_self (n:=Bearing.level p w)
  unfold seedTime Gauge.scale size
  rw [Cursor.starts,Cursor.initial] at g ⊢
  rw [TrackOrigin.tag,List.length_cons,List.length_append]
  omega

theorem template (i : Int) (l : 0≤i) :
    (unitClock p w).row (seedTime p w) i=(unitClock p w).x i := by
  let q := unitClock p w
  have u := Gauge.negative p w (Bearing.level p w) (Nat.le_refl _)
  have f := q.periodic 0 (Bearing.level p w) 2 i (Int.lt_of_lt_of_le u l)
  rw [Nat.zero_add,q.zero,Nat.mul_comm] at f
  exact f

/-- One fixed reference bit at each of the finitely many eastern
rays. The late reference time is used only to specify these bits. -/
def start (s : Nat) :=
  let q := unitClock p w
  fold (q.row (s-size p w)) (q.row (seedTime p w-size p w)) q.d id (size p w)

theorem opened (s : Nat) (l : size p w≤s) :
    start p w s=true ↔ east ((unitClock p w).row s) (unitClock p w).x 0 := by
  let q := unitClock p w
  let d := size p w
  have g : east (q.row (s-d)) (q.row (seedTime p w-d)) (q.d+1) := by
    intro i e
    rw [q.fixed _ _ (by omega),q.fixed _ _ (by omega)]
  have a : q.d-↑d+1=0 := by change Portico.cap p w-↑(size p w)+1=0;unfold Portico.cap size;omega
  have f := restore g d d
  rw [a,Gong.relative q rfl,Gong.relative q rfl,Nat.sub_add_cancel l,
    Nat.sub_add_cancel (fits p w)] at f
  exact f.trans (forall_congr' fun i => forall_congr' fun u =>
    show q.row s i=q.row (seedTime p w) i ↔ q.row s i=q.x i by rw [template p w i u])

theorem site (s k : Nat) (l : size p w≤s) :
    let q := unitClock p w
    frame (q.row (s-size p w)) k (q.d-↑k)=
      run ((Bearing.code p).row w) (1+s-size p w+k) s := by
  intro q
  rw [Gong.relative q rfl,←Gauge.member,Gauge.physical,frame,
    show 1+(s-size p w+k)=1+s-size p w+k by omega]
  have a : q.d=Portico.cap p w := rfl
  rw [a]
  congr 1
  unfold Portico.cap size at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
