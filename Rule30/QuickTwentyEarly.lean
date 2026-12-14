import Rule30.QuickTwentyRoute

/-!
Neither recurring instruction and none of the six latch words can
match during wave travel or receiver startup. This check only uses
the clock rail and is independent of all data.
-/
namespace Rule30.Quick.Seven.Repeater
open Decade (Rail Schedule packed rewind pairs)
open Twenty (Index token tag latch stage)

def NoSignal (z : Row) :=
  (∀ b : Bool, ¬(token b).fires z) ∧ ∀ i : Index, ¬(latch i).fires z
private def phase (s : Fin 5) : Nat := match s.val with
  | 0 => 1 | 1 => 9 | 2 => 4 | 3 => 5 | _ => 7
private abbrev Dark (r : Rail) :=
  ∀ s : Fin 5, ¬∀ j : Fin 15, r j.val=Twenty.ground (phase s) j.val

private theorem dark {r : Rail} (h : Dark r) (x : Nat) : NoSignal (packed r x) := by
  constructor
  · intro b m
    obtain ⟨s,l⟩ : ∃ s, phase s=tag b :=
      ⟨if b then 0 else 1, by cases b <;> rfl⟩
    apply h s
    intro j
    rw [l,←Decade.west r x]
    exact (Twenty.match_token.mp m).1 j
  intro i m
  obtain ⟨s,l⟩ : ∃ s, phase s=stage i :=
    ⟨if i.val<3 then 2 else if i.val=3 then 3 else 4,
      (show ∀ a : Index, phase (if a.val<3 then 2 else if a.val=3 then 3 else 4)=stage a
        by decide) i⟩
  apply h s
  intro j
  rw [l,←Decade.west r x]
  exact ((Twenty.wide i).mp m).1 j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem finish : ∀ b : Bool, ∀ j : Fin 18,
    Dark (rewind (Twenty.ground 0) (control b) j.val (18-j.val)) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem near : ∀ b : Bool, ∀ j : Fin 15,
    0<j.val → Dark (rewind (socket b) Jump.schedule (21-j.val) j.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem far : ∀ j : Fin 7,
    Dark (rewind (fun _ => false) Jump.schedule j.val 15) := by decide +kernel

private theorem equal_pairs (r s : Rail) (q : Decade.Pair) (k : Nat)
    (h : ∀ i, i<k → r i=s i) : pairs r q k=pairs s q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pairs,pairs,ih (fun _ hj => h _ (by omega)),h k (by omega)]

private theorem equal_clock (t u : Nat) (e : t%7=u%7) : Jump.schedule t=Jump.schedule u := by
  simp [Jump.schedule,base,e]

private theorem coincide (r s : Rail) (t u n k : Nat) (e : t%7=u%7)
    (l : k<n) : rewind r Jump.schedule t n k=rewind s Jump.schedule u (k+1) k := by
  induction k using Nat.strongRecOn generalizing r t u n with
  | ind k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rewind,rewind,equal_clock t u e,Decade.pull,Decade.pull]
      congr 1
      apply equal_pairs
      intro j hj
      rw [ih j hj r (t+1) (u+1) n (by omega) (by omega)]
      exact (ih j hj s (u+1) (u+1) k rfl hj).symm

private theorem kept (r : Rail) (t u n : Nat) (e : t%7=u%7) :
    rewind r Jump.schedule t n=rewind r Jump.schedule u n := by
  induction n generalizing t u with
  | zero => rfl
  | succ n ih =>
    rw [rewind,rewind,equal_clock t u e,ih (t+1) (u+1) (by omega)]

private theorem initial_dark (s : Bool) (d t : Nat) (p : d%7=0) (l : t<d) :
    Dark (rewind (socket s) Jump.schedule t (d-t)) := by
  by_cases e : d-t<15
  · rw [kept _ t (21-(d-t)) _ (by omega)]
    exact near s ⟨d-t,e⟩ (by dsimp;omega)
  intro b h
  apply far ⟨t%7,by omega⟩ b
  intro j
  rw [←h j]
  dsimp only
  let f : Rail := fun _ => false
  have a := coincide (socket s) f t (t%7) (d-t) j.val (by omega) (by omega)
  have z := coincide f f (t%7) (t%7) 15 j.val rfl j.isLt
  exact z.trans a.symm

theorem quiet (n : Nat) (g : Fin 16) (a b : Bool) (u t : Nat) (l : t<date n) :
    NoSignal (run (initial n g a b u) t) := by
  unfold date at l
  by_cases h : t<Jump.time n
  · change NoSignal (run (Decade.start (socket (Jump.positive g)) Jump.schedule
      (Jump.time n) (frame n g a b u)) t)
    rw [(accepted n g a b u).run _ _ (by omega)]
    exact dark (initial_dark _ _ _ (by unfold Jump.time;omega) h) _
  let v := t-Jump.time n
  have e : v<18 := by unfold v;omega
  rw [show t=Jump.time n+v by unfold v;omega,run_add,land]
  change NoSignal (run (Decade.start (Twenty.ground 0) (control (Jump.positive g)) 18
    (landed n g a b u)) v)
  rw [(receiver n g a b u).1.run _ _ (by omega)]
  exact dark (finish _ ⟨v,e⟩) _

end Rule30.Quick.Seven.Repeater
