import Rule30.BobbinRelayRailFifteenBranchPickShortLow
import Rule30.BobbinRelayRailFifteenBranchPickShortHigh

/-!
The short growth marker drives a common suffix. The incoming control rewrites the first
six cells. Every possible count, including zero, is carried through
the selected panel into the standard unrotated train.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Tape} {n i : Nat} {b : Bool}

theorem base (h : At x n mark) (w : Window x n 516 (panel b)) :
    Has x (n+516) (4+b.toNat) := by
  cases b
  · exact provenFor lastFive_ok (s:=pathLow) (w:=bits false) h w checkedLow
  · exact provenFor lastFive_ok (s:=pathHigh) (w:=bits true) h w checkedHigh

theorem add (h : At x n (line i)) (w : Window x n 516 (panel b)) :
    Has x (n+516) (i+(4+b.toNat)) := by
  induction i generalizing x with
  | zero => rw [Nat.zero_add];exact base h w
  | succ i ih =>
    obtain ⟨p,t⟩ := At.take (a:=pulse) (b:=line i) h
    have e : At x (n+516) pulse15 := (w.sweep p).trans (cycle b).1
    rw [Nat.succ_add]
    exact e.extend (b:=train (i+(4+b.toNat))) (ih t (w.cycle p (cycle b).2))

theorem splice (w : Window x n 19 (plate b))
    (z : Window x (n+19) 497 tailWord.testBit) : Window x n 516 (panel b) := by
  intro j hj
  by_cases l : j<19
  · exact (w j l).trans ((literal b).1 ⟨j,l⟩).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [←Nat.add_assoc]
  exact (z k (by omega)).trans ((literal b).2 ⟨k,by omega⟩).symm

variable {q : Carry} {p s : Tape} {a : Bool}

theorem made (h : At x n (q::line i)) (w : Window x n 516 (stock p))
    (c : circuit q p b) :
    Window (passes x 1) n 516 (panel b) ∧ state x (n+19)=cold := by
  have u : state x n=q := (List.cons.inj h).1
  have d : Window x n 19 p := fun j hj => (w j (by omega)).trans (if_pos hj)
  have t : state x (n+19)=cold := by
    rw [along,u,sameCarry (x:=drop x n) (y:=p) (l:=19) d,c.1]
  refine ⟨splice ?_ ?_, t⟩
  · have z := d.send
    rw [u] at z
    exact fun j l => (z j l).trans (c.2 ⟨j,l⟩)
  have z : Window x (n+19) 497 (fill cold tailWord.testBit) := by
    intro j hj
    rw [Nat.add_assoc,w _ (by omega),stock,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  have v := z.send
  rwa [t,unpack] at v

theorem gain (h : At x n (q::line i)) (w : Window x n 516 (stock p))
    (c : circuit q p b) : Has (passes x 1) (n+516) (i+(4+b.toNat)) :=
  add (List.cons.inj h).2 (made h w c).1

theorem select (h : At x n (q::line i)) (w : Window x n 516 (stock p))
    (c : circuit q p b) : Has (passes x 61) (n+516) (i+b.toNat) := by
  have r := (gain h w c).drop (j:=4) (by omega)
  rw [←passes_add,show i+(4+b.toNat)-4=i+b.toNat by omega] at r
  exact r

theorem raw (h : At x n (incoming false i)) (w : Window x n 516 (stock (single b))) :
    Has (passes x 61) (n+516) (i+b.toNat) := by
  have e : circuit cold (single b) b := by
    cases b <;> exact xorTable false _
  exact select h w e

theorem encoded (h : At x n (incoming b i)) (w : Window x n 516 (stock start)) :
    Has (passes x 61) (n+516) (i+b.toNat) := select h w (Pick.head b)

def feed (p s : Tape) := Rec.concat p 19
  (fill cold (Rec.concat tailWord.testBit 497 (fillTrace four s)))

theorem window (e : drop x n=feed p s) : Window x n 516 (stock p) := by
  intro j l
  rw [show x (n+j)=_ from congrFun e j,feed,stock,Rec.concat,Rec.concat]
  split
  · rfl
  exact fillLocal (n:=497) (fun _ h => if_pos h) cold _ (by omega)

theorem advance (h : At x n (q::line i)) (e : drop x n=feed p s) (c : circuit q p b) :
    Loaded (passes x 61) (n+516) (i+b.toNat) s := by
  have w := window e
  have t : drop (passes x 1) (n+19)=Rec.concat tailWord.testBit 497 (fillTrace four s) := by
    change drop (scan x) (n+19)=_
    rw [handover,(made h w c).2,Rec.split,e,feed,Rec.tail,unpack]
  have g := gain h w c
  rw [show i+(4+b.toNat)=i+b.toNat+4 by omega] at g
  have r : At (passes x 1) (n+516) (four++train (i+b.toNat)) := g
  rw [show 61=1+60 by decide,passes_add]
  exact ⟨r.take.2,restore four r.take.1
    (by rw [show n+516=n+19+497 by omega,Rec.split,t,Rec.tail])⟩

theorem loaded (h : At x n (incoming false i)) (e : drop x n=feed (single b) s) :
    Loaded (passes x 61) (n+516) (i+b.toNat) s := by
  have c : circuit cold (single b) b := by cases b <;> exact xorTable false _
  exact advance h e c

theorem xorGate (h : At x n (lamp a::line i)) (e : drop x n=feed (single b) s) :
    Loaded (passes x 61) (n+516) (i+(a ^^ b).toNat) s :=
  advance h e (xorTable a b)

theorem live (h : At x n (incoming b i)) (e : drop x n=feed start s) :
    Loaded (passes x 61) (n+516) (i+b.toNat) s :=
  advance h e (Pick.head b)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
