import Rule30.QuickTwentyDepth

/-!
The first high or low answer is preserved until the marked site 2
of phase seven. A replacement there will determine the first extra
instruction and the next primary result as well.
-/
namespace Rule30.Quick.Twenty
open Decade (packed)
open Pace (result Active)

def index (v : Bool) : Index := if v then 5 else 4
def capture (x : Nat) (v : Bool) := replace (word x 7) v
def copies (x : Nat) (v : Bool) := Watched.tick false (capture x v)
def resume (x : Nat) (v : Bool) := renew (copies x v)

abbrev Bridge (x : Nat) (r : Bool) :=
  Active x ∧ result x=r ∧ choose x=index r ∧
    ∀ v : Bool, result (resume x v)=(!v)

variable {x y : Nat} {r : Bool}

theorem of_agree (a : Agree x y 5) : result x=result y := by
  have p := a.sweep (t:=1) (n:=4)
  unfold result Pace.firstBit Pace.secondBit
  rw [p 2 (by decide),p 3 (by decide)]

theorem carry (a : Agree x y 25) (b : Bridge y r) : Bridge x r := by
  have h : Active x := by
    unfold Active Ready enable
    rw [a 0 (by decide),a 1 (by decide),a 2 (by decide)]
    exact b.1
  refine ⟨h,(of_agree (fun _ l => a _ (by omega))).trans b.2.1,?_,?_⟩
  · have u : word x (stage (choose y))%2^width (choose y) =
        word y (stage (choose y))%2^width (choose y) :=
      equal_mod (Decade.agree (n:=width (choose y)) (t:=stage (choose y))
        schedule (fun _ l => a _ (by have := bounds (choose y);omega)))
    have p := ((valid h).2 (choose y)).mp (u.trans (((valid b.1).2 _).mpr rfl))
    exact p.symm.trans b.2.2.1
  intro v
  have e : Agree (capture x v) (capture y v) 18 :=
    same (Decade.agree (t:=7) (n:=18) schedule a) v
  have f : Agree (resume x v) (resume y v) 5 :=
    Decade.agree (t:=12) (n:=5) outer (e.tick (n:=17) false)
  exact (of_agree f).trans (b.2.2.2 v)

theorem placement (b : Bridge x r) : stage (choose x)=7 := by
  rw [b.2.2.1];cases r <;> rfl

theorem hold (b : Bridge x r) : run (row x) 7 2=r := by
  have d := (decision b.1).actual
  rw [placement b,read b.1,b.2.1] at d
  exact d

theorem flip_step (b : Bridge x r) (v : Bool) :
    run (put (run (row x) 7) v) 1=second (copies x v) := by
  have p := ((valid b.1).2 (choose x)).mpr rfl
  have a := act p v 1 (by rw [placement b];decide)
  rw [placement b] at a
  rw [show_at b.1.1 7 (by decide),a]
  unfold second copies capture through
  rw [show 8=7+1 by decide,Decade.word,Decade.word]
  unfold remaining schedule
  rw [placement b]
  rfl

theorem flip_result (b : Bridge x r) (v : Bool) :
    answer (run (put (run (row x) 7) v) 13)=(!v) := by
  rw [show 13=1+12 by decide,run_add,flip_step b,reset_all,read (renewed _)]
  exact b.2.2.2 _

theorem next_result (b : Bridge x r) : result (next x)=(!r) := by
  have h := flip_result b r
  have k : put (run (row x) 7) r=run (row x) 7 := by
    funext i
    rw [put]
    split
    · next e => rw [e,hold b]
    rfl
  rw [k,←run_add,show 7+13=20 by decide,pass b.1.1,read (reset b.1.1)] at h
  exact h

end Rule30.Quick.Twenty
