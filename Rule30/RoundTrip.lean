import Rule30.ReturnRunway

/-!
A single raw input bit travels right and then passes back through its
input site on the way to a fixed, continuously watched alarm. The
turn and release are programmed in the initial left half-line.
-/
namespace Rule30.FastReturn
open Motion ReturnMemory

def origin (k m : Nat) : Int := 6*(m:Int)+8-k
def delay (k : Nat) := 10*k+20
def first (k m : Nat) := delay k+10*m

def Flight (x : Row) (b : Bool) (k m : Nat) :=
  Travel x (origin k m) (!b) (rail destination m) k 0

variable {x : Row} {k m n : Nat} {b : Bool}

theorem Flight.outbound (h : Flight x b k m) (i : Nat) (hi : i<k) :
    run x (10*i+2) (origin k m+i+1)=(!b) := Travel.sample h i hi

theorem Flight.handoff (h : Flight x b k m) : Ready (run x (delay k)) m b := by
  have p := Travel.returning h
  rw [show origin k m+k-8=6*(m:Int) by unfold origin;omega,
    arriving,Bool.not_not] at p
  exact ⟨p.1,p.2⟩

theorem Flight.inbound (h : Flight x b k m) (i : Nat) (hi : i≤m) :
    run x (delay k+10*i) (6*(m:Int)-6*(i:Int)+1)=b := by
  rw [run_add]
  exact sample h.handoff.data h.handoff.left i hi

theorem Flight.reports (h : Flight x b k m) (room : 3*delay k+19≤m) (t : Nat) :
    alarm.fires (run x t) ↔ first k m≤t ∧ (t-first k m)%17=0 ∧ b=true := by
  cases m with
  | zero => omega
  | succ m => exact FastReturn.handoff h.handoff (by omega) t

def controller (k m : Nat) := route (rail destination m) k 0
def size (k m : Nat) := 3184+1446*m+1439*k

private theorem tail (m : Nat) : Tailed (rail destination m) (296+1446*m) := by
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    rw [show 296+1446*(m+1)=296+1446*m+144*10+6 by omega]
    exact (ih.code_of glide).place_of shoulder

theorem background (k m : Nat) : Tailed (controller k m) (size k m) := by
  induction k with
  | zero =>
    have e := (((tail m).code_of back).place_of join).code_of turn
    rw [show size 0 m=296+1446*m+144*14+8+144*6 by unfold size;omega]
    exact e
  | succ k ih =>
    let a := size k m-1
    rw [show size k m=a+1 by unfold a size;omega] at ih
    rw [show size (k+1) m=a+144*10 by unfold a size;omega]
    exact ih.omit_of.code_of forward

def seed (k m : Nat) (b : Bool) : Row := fun i =>
  let j := origin k m
  if i≤j then controller k m (j-i).toNat
  else if i≤j+13 then RightMemory.payload (!b) (i-j) else false

theorem input (k m : Nat) (b : Bool) : seed k m b (origin k m+3)=b := by
  simp only [seed,if_neg (by omega : ¬origin k m+3≤origin k m),
    if_pos (by omega : origin k m+3≤origin k m+13),
    show origin k m+3-origin k m=3 by omega]
  exact (RightMemory.bit (!b)).trans (Bool.not_not b)

theorem independent (k m : Nat) (b : Bool) (i : Int) (hi : i≠origin k m+3) :
    seed k m b i=seed k m false i := by
  cases b
  · rfl
  simp only [seed]
  split
  · rfl
  split
  · have e := RightMemory.one_cell (i-origin k m) (by omega)
    rw [RightMemory.seed,RightMemory.seed,if_neg (by omega : ¬i-origin k m≤0),
      if_neg (by omega : ¬i-origin k m≤0)] at e
    exact e.symm
  rfl

theorem launch (k m : Nat) (b : Bool) : Flight (seed k m b) b k m := by
  constructor
  · intro i
    rw [seed,if_pos (by omega : origin k m-↑i≤origin k m),controller]
    congr 1
    omega
  apply ReturnMemory.start
  intro i lo hi
  rw [seed,if_neg (by omega : ¬origin k m+i≤origin k m),
    if_pos (by omega : origin k m+i≤origin k m+13),
    show origin k m+i-origin k m=i by omega]

/-- All cells after the thirteen-bit payload can be chosen independently.
The cell at origin+3 carries the actual input bit. -/
theorem robust (p : ∀ i : Int, i≤origin k m+13 → i≠origin k m+3 →
    x i=seed k m false i) : Flight x (x (origin k m+3)) k m := by
  let b := x (origin k m+3)
  have e : ∀ i : Int, i≤origin k m+13 → x i=seed k m b i := by
    intro i hi
    by_cases at3 : i=origin k m+3
    · rw [at3,input]
    rw [p i hi at3,independent k m b i at3]
  constructor
  · intro i
    rw [e _ (by omega)]
    exact (Travel.controller (launch k m b)) i
  apply ReturnMemory.start
  intro i lo hi
  rw [e _ (by omega),seed,if_neg (by omega : ¬origin k m+i≤origin k m),
    if_pos (by omega : origin k m+i≤origin k m+13),
    show origin k m+i-origin k m=i by omega]

def encoding (plan : List Bool → Nat × Nat) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w :=
    let (k,m) := plan w.tail
    origin k m-↑(size k m)+1
  data w :=
    let (k,m) := plan w.tail
    List.ofFn fun i : Fin (size k m+13) =>
      seed k m (w.head?.getD false) (origin k m-↑(size k m)+1+i.val)

theorem physical (plan : List Bool → Nat × Nat) (w : List Bool) :
    (encoding plan).row w=seed (plan w.tail).1 (plan w.tail).2 (w.head?.getD false) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · rw [Latched.left_at,←background (plan w.tail).1 (plan w.tail).2]
    simp only [seed,if_pos (by omega : i≤origin (plan w.tail).1 (plan w.tail).2)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  simp only [Period.read,seed,if_neg (by omega : ¬i≤origin (plan w.tail).1 (plan w.tail).2),
    if_neg (by omega : ¬i≤origin (plan w.tail).1 (plan w.tail).2+13)]
  simp

def round (n : Nat) := (6*n+10,180*n+379)
def trips := encoding (fun w => round w.length)
def source (n : Nat) : Int := 1074*(n:Int)+2275
def finish (n : Nat) := 1860*n+3910

theorem location (n : Nat) : origin (6*n+10) (180*n+379)+3=source n := by
  unfold origin source
  omega

theorem round_trip (h : Flight x b (6*n+10) (180*n+379)) :
    run x 22 (source n)=(!b) ∧ run x (70*n+120) (source n)=b ∧
    ∀ t : Nat, alarm.fires (run x t) ↔ finish n≤t ∧ (t-finish n)%17=0 ∧ b=true := by
  refine ⟨?_,?_,?_⟩
  · rw [←location,show origin (6*n+10) (180*n+379)+3=
        origin (6*n+10) (180*n+379)+↑(2:Nat)+1 by omega]
    exact h.outbound 2 (by omega)
  · rw [show 70*n+120=delay (6*n+10)+10*n by unfold delay;omega,
      show source n=6*↑(180*n+379:Nat)-6*(n:Int)+1 by unfold source;omega]
    exact h.inbound n (by omega)
  intro t
  rw [show finish n=first (6*n+10) (180*n+379) by unfold finish first delay;omega]
  exact h.reports (by unfold delay;omega) t

theorem round_input (w : List Bool) :
    trips.row w (source w.tail.length)=w.head?.getD false := by
  rw [trips,physical,←location]
  exact input _ _ _

theorem travels (w : List Bool) :
    Flight (trips.row w) (w.head?.getD false) (6*w.tail.length+10)
      (180*w.tail.length+379) := by
  rw [trips,physical]
  exact launch _ _ _

theorem reports (w : List Bool) (t : Nat) :
    let n := w.tail.length
    alarm.fires (run (trips.row w) t) ↔
      finish n≤t ∧ (t-finish n)%17=0 ∧ w.head?.getD false=true :=
  (round_trip (travels w)).2.2 t

theorem detects (w : List Bool) :
    alarm.eventually (trips.row w) ↔ w.head?.getD false=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((reports w t).mp h).2.2
  intro e
  exact ⟨finish w.tail.length,(reports w _).mpr ⟨Nat.le_refl _,by simp,e⟩⟩

end Rule30.FastReturn
