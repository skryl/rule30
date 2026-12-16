import Rule30.CompassGrowthCounterRacePairTagNandVetoPack

/-!
Five distinct single-cell vetoes of the terminating 10 orbit.
Each change alone puts the receiver in a certified stationary
invariant. No later edits are needed to maintain the pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Queue.Flare (Base bit)
open Cancel (meet Held color)
open Center.Reverse (word)
open Stop (detector)

inductive Pin
  | input
  | nand
  | and
  | returnNand
  | returnAnd

def Pin.time : Pin → Nat
  | .input => 1
  | .nand => 2
  | .and => 3
  | .returnNand => 9
  | .returnAnd => 10

def Pin.site : Pin → Int
  | .input | .and => 10
  | .nand | .returnAnd => 9
  | .returnNand => 8

def Pin.value : Pin → Bool
  | .and | .returnAnd => true
  | _ => false

def change (p : Pin) (z : Row) := Growth.replace z p.site p.value

theorem Pin.bounds (p : Pin) : 1≤p.time ∧ p.time≤10 ∧ 8≤p.site ∧ p.site≤10 := by
  cases p <;> decide

def stopped (n : Nat) (p : Pin) := run (panel n false) p.time
def raised (n : Nat) (p : Pin) := change p (stopped n p)

variable {n t s : Nat} {z : Row}

private theorem base_at (n t : Nat) (l : t≤10) :
    Base (run (panel n false) t) 6 (color ((9+t)%11)) := by
  induction t with
  | zero => rw [run];exact (initial n false).pure
  | succ t ih =>
    have m := cold_sample n t 6 (by omega) (by omega)
    have h : bit (color ((9+t)%11)-1)=true ∨ run (panel n false) t 6=bit (color ((9+t)%11)) := by
      rw [m]
      exact (by decide +kernel : ∀u : Fin 10,bit (color ((9+u.val)%11)-1)=true ∨
        narrow u.val 6=bit (color ((9+u.val)%11))) ⟨t,by omega⟩
    have f := (ih (by omega)).next (d:=false) (.inr h)
    apply f.phase
    unfold color Queue.Flare.back
    simp
    omega

theorem latch (n : Nat) (p : Pin) :
    stopped n p p.site=(!p.value) ∧ raised n p p.site=p.value ∧
    (∀i,i≠p.site → raised n p i=stopped n p i) ∧
    Held (raised n p) ((9+p.time)%11) := by
  obtain ⟨a,b,c,d⟩ := p.bounds
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [stopped,cold_sample _ _ _ (by omega) (by omega)]
    cases p <;> decide +kernel
  · rw [raised,change,Growth.replace,if_pos rfl]
  · intro i e
    rw [raised,change,Growth.replace,if_neg e]
  · intro i e
    rw [raised,change,Growth.replace,if_neg (by omega),stopped,base_at n p.time b _ e]
  rw [Center.words_equal (x:=raised n p) (y:=change p (narrow p.time)) (b:=6)
    (fun i e => by
      rw [raised,change,change,Growth.replace,Growth.replace,stopped,
        cold_sample _ _ _ (by omega) (by omega)])]
  cases p <;> decide +kernel

theorem held_forever (a : Held z s) (l : s<11) (t : Nat) :
    Held (run z t) ((s+t)%11) := by
  induction t with
  | zero => rw [run,Nat.add_zero,Nat.mod_eq_of_lt l];exact a
  | succ t ih =>
    rw [run,show (s+(t+1))%11=((s+t)%11+1)%11 by omega]
    exact Cancel.Held.tick ih (by omega)

theorem silent (a : Held z s) (l : s<11) :
    ¬detector.eventually z ∧ (∀t,¬alarm z t) ∧ ∀t,¬flash z t := by
  have e (u : Nat) : run z u 4=clock (s+u) := by
    rw [(held_forever a l u).1 4 (by decide),clock]
    apply Queue.Flare.same
    unfold color
    omega
  have q (t : Nat) : ¬flash z t := by
    rintro ⟨u,rfl,g⟩
    have f := (by decide +kernel : ∀i : Fin 11,¬(clock i.val=true ∧
      clock (i.val+1)=true ∧ clock (i.val+2)=true)) ⟨(s+u)%11,by omega⟩
    have p (j : Nat) : run z (u+j) 4=clock ((s+u)%11+j) := by
      rw [e,clock,clock];apply Queue.Flare.same;omega
    have p0 : run z u 4=clock ((s+u)%11) := p 0
    rw [triple,p0,p 1,p 2] at g
    exact f g
  refine ⟨?_,fun t => unlit (q t) (fun u _ => (held_safe (held_forever a l u) (by omega)).1),q⟩
  rintro ⟨u,f⟩
  exact (held_forever a l u).1.quiet (by decide) (by unfold color;omega) ((Stop.fires _).mp f)

theorem return_pair (n : Nat) (p : Pin) (j : Nat) :
    let z := run (raised n p) (11-p.time+11*j)
    Cycle z ∧ Feed z ∧ Drop z := by
  have f := p.bounds
  have h := held_forever (l:=by omega) ((latch n p).2.2.2) (11-p.time+11*j)
  rw [show ((9+p.time)%11+(11-p.time+11*j))%11=9 by omega] at h
  have c := PairTag.held h
  exact ⟨c,feed c,drop c⟩

theorem rescued (n : Nat) (p : Pin) :
    ¬detector.eventually (raised n p) ∧ (∀t,¬alarm (raised n p) t) ∧ ∀t,¬flash (raised n p) t :=
  silent (latch n p).2.2.2 (by omega)

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
