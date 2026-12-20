import Rule30.BobbinLogicReturnCallsAgesDirectPrismOne

/-! A phase-four run can grow without bound. Its counts repeat after
15 sweeps. An attempted change to phase one also sees exactly the
same normalized profile every 15 sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Ring
open Tail.Pulse (profile)
open Tail.Pulse.Lock (row drift follows measure Counts)
open Drift (Sends)
open Action (rep act)
set_option Elab.async false
set_option maxRecDepth 30000

def four : Nat → Tape → Tape
  | 0,w => w
  | n+1,w => four n (row 4 w)

def advance : Nat → Counts → Counts
  | 0,c => c
  | n+1,c => advance n (Tail.Pulse.Lock.step c)

variable {x y m s : Tape} {p : Digit}

theorem zero (h : (3:Digit)∉x) (p : Digit) : (send p x).write=p := by
  induction x with
  | nil => rfl
  | cons j x ih =>
    rw [send.cons,Fifo.next,if_neg (show j≠3 by rintro rfl;exact h (by simp))]
    exact ih (fun a => h (List.mem_cons_of_mem _ a))

theorem spread (h : (3:Digit)∉x) (p : Digit) (y : Tape) :
    row p (x++y)=row p x++row p y := by
  rw [row,send.append,zero h]
  rfl

theorem clean (h : (3:Digit)∉x) (n : Nat) :
    (3:Digit)∉four n x ∧ Tail.Pulse.Lock.count (four n x)=advance n (Tail.Pulse.Lock.count x) := by
  induction n generalizing x with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    obtain ⟨k,l⟩ := follows x h
    rw [four,advance,←l]
    exact ih k

theorem together (h : (3:Digit)∉x) (n : Nat) (y : Tape) :
    four n (x++y)=four n x++four n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [four,spread h,ih (follows _ h).1,four,four]

theorem units : ∀i : Digit,i≠3 →
    Same (row 1 (four 15 [i])) (row 1 [i]) := by
  unfold Same
  decide +kernel

theorem repeats (h : (3:Digit)∉x) :
    profile (row 1 (four 15 x))=profile (row 1 x) := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    have z : i≠3 := by rintro rfl;exact h (by simp)
    have k : (3:Digit)∉[i] := by simp [Ne.symm z]
    change profile (row 1 (four 15 ([i]++x)))=profile (row 1 ([i]++x))
    rw [together k,spread (clean k 15).1,spread k]
    exact (units _ z).join (ih (fun a => h (List.mem_cons_of_mem _ a)))

set_option maxHeartbeats 4000000 in
theorem periodic (c : Counts) : advance 15 c=c := by
  cases c
  decide +kernel +revert

def short (a : State) :=
  a.ones.length≠unitWord.length ∧ ∀j : Digit,(profile (Normal.move j a.ones)).write≠0

def forcedFour (a b : Counts) :=
  ∀j : Digit,drift j a=0 → drift j b=0 → j=4

def escape (a b : Counts) :=
  ∀j : Digit,drift j a=0 → drift j b=0 → j=4 ∨ j=1

def guard (x y : Tape) :=
  Tail.Pulse.Lock.count y≠Tail.Pulse.Lock.empty ∧
    (forcedFour (Tail.Pulse.Lock.count x) (Tail.Pulse.Lock.count y) ∨
      (escape (Tail.Pulse.Lock.count x) (Tail.Pulse.Lock.count y) ∧ short (profile (row 1 x))))

def cycle (x y : Tape) := ∀n : Fin 15, guard (four n.val x) (four n.val y)

theorem reset (h : (3:Digit)∉x) (k : (3:Digit)∉y) :
    guard (four 15 x) (four 15 y) ↔ guard x y := by
  rw [guard,guard,(clean h _).2,(clean k _).2,periodic,periodic,repeats h]

theorem survives (h : (3:Digit)∉x) (k : (3:Digit)∉y) (c : cycle x y) :
    cycle (row 4 x) (row 4 y) := by
  intro n
  rw [←four,←four]
  by_cases e : n.val.succ=15
  · rw [e,reset h k]
    exact c 0
  exact c ⟨n.val+1,by omega⟩

theorem excluded (g : short (profile (row 1 x))) (d : Sends (1::p::s) x (1::p::s) unitWord) :
    False := by
  have v := (Tail.Pulse.Lock.stable (Tail.Pulse.Lock.stable d).2).2
  have a : row p (row 1 x)=Normal.move p (profile (row 1 x)).ones := by
    rw [row,translate];rfl
  rw [a] at v
  cases s with
  | nil =>
    have l := congrArg List.length v.2
    change (Normal.move _ _).length=_ at l
    rw [Normal.move,List.length_map] at l
    exact g.1 l
  | cons i s => exact g.2 p (Tail.Pulse.Lock.stable v).1

theorem misses (g : Tail.Pulse.Lock.count (row 4 y)≠Tail.Pulse.Lock.empty) (p : Digit) :
    row p y≠rep [2] 5 := by
  intro e
  have l : row 4 y=Normal.move (4-p) (row p y) := by
    change Branch.sec y 4=Normal.move (4-p) (Branch.sec y p)
    rw [←Normal.add,show ∀d : Digit,4-d+d=4 by decide]
  rw [l,e] at g
  exact g ((show ∀q : Digit,Tail.Pulse.Lock.count (Normal.move (4-q) (rep [2] 5))=Tail.Pulse.Lock.empty by decide +kernel) p)

theorem trapped (h : (3:Digit)∉x) (k : (3:Digit)∉y) (e : (3:Digit)∉m)
    (c : cycle x y) (d : Sends s x s unitWord)
    (g : Sends (act m s) y (act m s) (rep [2] 5)) : False := by
  induction s generalizing x y m with
  | nil =>
    have l : y=rep [2] 5 := g.2
    have b : Tail.Pulse.Lock.count y≠Tail.Pulse.Lock.empty := (c 0).1
    rw [l] at b
    exact b rfl
  | cons p s ih =>
    rw [act,zero e] at g
    have w := (Tail.Pulse.Lock.stable g).2
    have a := (Tail.Pulse.Lock.stable d).2
    cases s with
    | nil => exact misses (c 1).1 p w.2
    | cons i s =>
      have b := (Tail.Pulse.Lock.stable a).1
      have j := (Tail.Pulse.Lock.stable w).1
      rw [measure p x h] at b
      rw [measure p y k] at j
      have z : p=4 := by
        apply Classical.byContradiction
        intro v
        have r : guard x y := c 0
        rcases r.2 with l|⟨l,u⟩
        · exact v (l p b j)
        have f := (l p b j).resolve_left v
        subst p
        exact excluded u d
      subst p
      exact ih (follows _ h).1 (follows _ k).1 (follows _ e).1 (survives h k c) a w

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Ring
