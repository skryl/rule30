import Rule30.CompassGrowthCounterRacePairTagNandDecode

/-!
The ordinary source reaches the very same empty dates. Before
then the raw head is valid on every command and the fixed alarm
remains silent on every intervening Rule 30 tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Stop (detector)

def after (c : Config) := iterateSource CTS.next c
def source (n : Nat) (x y : Bool) := after (CTS.initial program (input n x y))
def alive (n : Nat) (x y : Bool) (i : Nat) :=
  ∀j<i,¬CTS.halted (source n x y j)

variable {n i k : Nat} {x y : Bool} {c : Config}

theorem plus (c : Config) (m j : Nat) : after c (m+j)=after (after c m) j := by
  unfold after
  induction m generalizing c with
  | zero => rw [Nat.zero_add,iterateSource]
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem next (c : Config) (m : Nat) : after c (m+1)=CTS.next (after c m) := plus c m 1

theorem pop (w : Tape) :
    after (cfg 0 (false::false::true::w)) 3=cfg 0 w := by
  change CTS.next (cfg 2 (true::w))=_
  simp [CTS.next,cfg,program]

theorem entered (w : Tape) (r : Nat) : after (cfg 0 (pad r w)) (3*r)=cfg 0 w := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.mul_succ,pad,Nat.add_comm,plus,pop,ih]

theorem suffix (n : Nat) (x y : Bool) (j : Nat) :
    source n x y (3*loops n+j)=after (cfg 0 [x,y]) j := by
  rw [source,plus]
  change after (after (cfg 0 (pad (loops n) [x,y])) _) _=_
  rw [entered]

theorem repeats (n j : Nat) :
    let r := source n true true
    let k := 3*loops n+3*j
    r k=cfg 0 [true,true] ∧ r (k+1)=cfg 1 [true,false] ∧
    r (k+2)=cfg 2 [false,true,true] := by
  have e : after (cfg 0 [true,true]) (3*j)=cfg 0 [true,true] := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,plus,ih];rfl
  dsimp only
  rw [Nat.add_assoc,Nat.add_assoc,suffix,suffix,suffix,plus,plus,e]
  exact ⟨rfl,rfl,rfl⟩

theorem earlier {m : Nat} (h : i≤m) (a : ¬CTS.halted (after c m)) :
    ¬CTS.halted (after c i) := by
  intro p
  apply a
  clear a
  induction h with
  | refl => exact p
  | step _ ih =>
    unfold CTS.halted at ih
    rw [next,CTS.halted,CTS.next,ih]
    exact ih

def EmptyAt (n : Nat) (x y : Bool) (k : Nat) :=
  let j := 3*loops n+k
  alive n x y j ∧ CTS.halted (source n x y j) ∧ first (code.row (input n x y)) (date j)

theorem empty_dates (n : Nat) :
    EmptyAt n false false 2 ∧ EmptyAt n false true 5 ∧ EmptyAt n true false 3 := by
  have f (x y : Bool) (r : Nat) (g : ¬CTS.halted (after (cfg 0 [x,y]) r)) :
      alive n x y (3*loops n+(r+1)) := by
    intro j h
    apply earlier (m:=3*loops n+r) (by omega)
    change ¬CTS.halted (source n x y _)
    rwa [suffix]
  have a := exact_empty n
  dsimp only [EmptyAt]
  rw [suffix,suffix,suffix,
    show date (3*loops n+2)=tick n+2 by unfold date tick start stamp;omega,
    show date (3*loops n+5)=tick n+13 by unfold date tick start stamp;omega,
    show date (3*loops n+3)=tick n+11 by unfold date tick start stamp;omega]
  exact ⟨⟨f _ _ 1 (List.cons_ne_nil _ _),rfl,a.1⟩,
    ⟨f _ _ 4 (List.cons_ne_nil _ _),rfl,a.2.1⟩,
    ⟨f _ _ 2 (List.cons_ne_nil _ _),rfl,a.2.2.1⟩⟩

private theorem phase (h : ¬CTS.halted c) :
    (CTS.next c).phase.val=(c.phase.val+1)%3 := by
  rw [CTS.next]
  split
  · contradiction
  rfl

private theorem pace (h : c.phase.val=i%3) : date i+duration c=date (i+1) := by
  unfold date duration stamp
  split <;> omega

theorem timeline (h : alive n x y i) :
    At (source n x y i) (run (code.row (input n x y)) (date i)) ∧
    (source n x y i).phase.val=i%3 := by
  rw [encoded]
  induction i with
  | zero => exact ⟨begin_at n x y,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (fun _ g => h _ (by omega))
    have e : ¬CTS.halted (source n x y i) := h i (by omega)
    have f := (a.advance e).1
    have r : source n x y (i+1)=CTS.next (source n x y i) := next ..
    rw [←run_add,pace b] at f
    rw [r,phase e,b]
    exact ⟨f,by omega⟩

private theorem compare (h : alive n x y i) (e : EmptyAt n x y k) :
    let z := code.row (input n x y)
    (alarm z (date i) ↔ CTS.halted (source n x y i)) ∧ ∀t<date i,¬alarm z t := by
  obtain ⟨a,d,r⟩ := e
  have g : i≤3*loops n+k := Nat.le_of_not_gt (fun l => h _ l d)
  by_cases b : i=3*loops n+k
  · subst i
    exact ⟨iff_of_true r.1 d,r.2⟩
  have u : date i<date (3*loops n+k) := by unfold date stamp;omega
  exact ⟨iff_of_false (r.2 _ u) (a _ (by omega)),fun _ l => r.2 _ (by omega)⟩

theorem exact_time (h : alive n x y i) :
    let z := code.row (input n x y)
    let c := source n x y i
    At c (run z (date i)) ∧
    (¬CTS.halted c → c.tape.head?=some (read c (run z (date i)))) ∧
    (alarm z (date i) ↔ CTS.halted c) ∧ ∀t<date i,¬alarm z t := by
  have a := (timeline h).1
  refine ⟨a,a.head,?_⟩
  cases x <;> cases y
  · exact compare h (empty_dates n).1
  · exact compare h (empty_dates n).2.1
  · exact compare h (empty_dates n).2.2
  have f := (exact_empty n).2.2.2
  exact ⟨iff_of_false (f _) (fun p => (busy n).1 ((correct _ _ _).mp ⟨i,p⟩)),fun _ _ => f _⟩

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
