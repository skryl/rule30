import Rule30.CompassGrowthCounterRacePairTagNandFeedback

/-!
Retain the complete history when changing either input or the
first of two generated symbols. The same eight-site detector
remains exact from the initial row, including across both edits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Guard (splice)

def high (r : Nat → Row) (t : Nat) :=
  ∃u,t=u+2 ∧ r u 4=true ∧ r (u+1) 4=true ∧ r (u+2) 4=true

def seen (r : Nat → Row) (t : Nat) :=
  high r t ∨ (∃u,t=u+1 ∧ warn (r u)) ∨ endNow (r t)

def clean (r : Nat → Row) (t : Nat) :=
  (∀u<t,Safe (r u)) ∧ ∀u≤t,¬high r u

def exactHit (r : Nat → Row) (t : Nat) := seen r t ∧ ∀u<t,¬seen r u

def flip (r : Nat → Row) (t : Nat) := splice r t (pointIn (r t) false)

def add (n : Nat) (i : Int) :=
  splice (run (code.row (input n true false))) (tick n) (raiseAt (panel n false) i)

variable {r : Nat → Row} {t k u : Nat} {z : Row}

theorem ordinary (z : Row) (t : Nat) : seen (run z) t ↔ alarm z t := Iff.rfl

private theorem next_row (r : Nat → Row) (t j : Nat) (z : Row) :
    splice r t z (t+j)=run z j := by
  rw [splice,if_neg (by omega),Nat.add_sub_cancel_left]

private theorem keep (a : clean r t) (e : z 4=r t 4) (b : step z 4=false)
    (h : ∀j<k,¬flash z j) (l : u<t+k) : ¬high (splice r t z) u := by
  have m (i : Nat) (g : i≤t) : splice r t z i 4=r i 4 := by
    by_cases d : i<t
    · rw [splice,if_pos d]
    rw [show i=t by omega,splice,if_neg (by omega),Nat.sub_self]
    exact e
  rintro ⟨i,rfl,p,q,v⟩
  by_cases g : i+2≤t
  · rw [m _ (by omega)] at p q v
    exact a.2 _ g ⟨i,rfl,p,q,v⟩
  by_cases s : i<t
  · rw [show i+2=t+1 by omega,next_row] at v
    exact Bool.false_ne_true (b.symm.trans v)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt s)
  rw [Nat.add_assoc,next_row] at q v
  rw [next_row] at p
  exact h (j+2) (by omega) ⟨j,rfl,p,q,v⟩

private theorem dark_series (a : clean r t) (e : z 4=r t 4) (b : step z 4=false)
    (h : ∀j<k,¬flash z j) (s : ∀j<k,Safe (run z j)) (l : u<t+k) :
    ¬seen (splice r t z) u := by
  have m (i : Nat) (q : i≤u) : Safe (splice r t z i) := by
    by_cases d : i<t
    · rw [splice,if_pos d];exact a.1 _ d
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt d)
    rw [next_row]
    exact s _ (by omega)
  rintro (v|⟨i,rfl,v⟩|v)
  · exact keep a e b h l v
  · exact (m i (by omega)).1 v
  exact (m _ (by omega)).2 v

theorem conclude (a : clean r t) (c : Cycle (r t)) : exactHit (flip r t) (t+13) := by
  have g := gate_of c
  have p : pointIn (r t) false 4=r t 4 := by rw [pointIn,Growth.replace,if_neg (by decide)]
  have b : step (pointIn (r t) false) 4=false := g.arrival.column (t:=0) (by decide)
  refine ⟨.inl ?_,fun _ l => dark_series a p b g.flash.2 (fun _ h => changed c h) l⟩
  obtain ⟨i,e,h⟩ := g.flash.1
  refine ⟨t+i,by omega,?_⟩
  rw [flip,Nat.add_assoc,Nat.add_assoc,next_row,next_row,next_row]
  exact h

theorem from_start (n j : Nat) :
    let r := run (code.row (input n true true))
    let t := tick n+11*j
    exactHit (flip r t) (t+13) := by
  rw [encoded]
  dsimp only
  have c := (initial n true).live rfl
  apply conclude
  · refine ⟨?_,fun _ _ => (busy n).2 _⟩
    intro i _
    by_cases l : i≤tick n
    · exact early_window l
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge l)
    rw [run_add,arrives,(initial n true).same]
    exact (held_safe (c _) (by omega)).1
  rw [run_add,arrives,(initial n true).same]
  exact c.again j

theorem both (n j : Nat) {i : Int} (hi : i=10 ∨ i=11) :
    let r := add n i
    let t := tick n+11*j
    (∀u,¬seen r u) ∧ Feed (r t) ∧ Drop (r t) ∧ exactHit (flip r t) (t+13) := by
  let p := run (code.row (input n true false))
  let w := raiseAt (panel n false) i
  have c : Cycle w := (raised n hi).2.2
  have a : clean p (tick n) := by
    unfold p
    rw [encoded]
    exact ⟨fun _ l => early_window (by omega),fun _ l => (delay n).2.2 _ (by omega)⟩
  have e : w 4=p (tick n) 4 := by
    rw [show p=run (code.row (input n true false)) by rfl,encoded,arrives,(initial n false).same]
    exact (raised n hi).2.1 4 (by omega)
  have b : step w 4=false := (c.clock 1).trans (by decide)
  have h (u : Nat) : ¬flash w u := by
    rintro ⟨v,rfl,d⟩
    have q := (by decide +kernel : ∀i : Fin 11,¬(clock i.val=true ∧
      clock (i.val+1)=true ∧ clock (i.val+2)=true)) ⟨(9+v)%11,by omega⟩
    have f (j : Nat) : run w (v+j) 4=clock ((9+v)%11+j) := by
      rw [c.clock,clock,clock];apply Queue.Flare.same;omega
    have f0 : run w v 4=clock ((9+v)%11) := f 0
    rw [triple,f0,f 1,f 2] at d
    exact q d
  have m (u : Nat) : Safe (run w u) := (held_safe (c u) (by omega)).1
  have g : clean (add n i) (tick n+11*j) := by
    constructor
    · intro u _
      by_cases l : u<tick n
      · rw [add,splice,if_pos l]
        exact a.1 _ l
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
      rw [add,next_row]
      exact m _
    intro u _
    exact keep (k:=u+1) a e b (fun _ _ => h _) (by omega)
  have f : Cycle (add n i (tick n+11*j)) := by
    rw [add,next_row];exact c.again j
  exact ⟨fun u => dark_series (k:=u+1) a e b (fun _ _ => h _) (fun _ _ => m _) (by omega),
    feed f,drop f,conclude g f⟩

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
