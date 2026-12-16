import Rule30.CanalBallotBack
import Rule30.WatchHeadCanalPollLocal

/-!
Every exact Poll installation after a quiet history has a short past
when it accepts. Two opposite outputs after a single changed site
require the edit to be at most one tick old.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot
open Ancestry Packet
open Repetition (vote)
set_option Elab.async false

def index (a b c : Bool) : Vote :=
  ⟨a.toNat+2*b.toNat+4*c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩

variable {x y : Row} {d : Int} {p t i : Nat} {a b c e f g : Bool} {m n : Vote}

theorem ballot (a b c : Bool) : passes (index a b c) ↔ vote a b c=true := by
  cases a <;> cases b <;> cases c <;> decide

theorem read (h : Poll.Input x d a b c) : Exact x d (index a b c) := by
  have w : Has x (d+1) 288 (Poll.word a b c) := by
    intro j l
    rw [h _ (by omega),Poll.stand _ _ _ _ _ (by omega),upper]
  rw [exact_iff]
  apply w.replace (by decide)
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem phase (l : Lower x d p) (q : Quiet x d t) (h : Poll.Input (run x t) d a b c) :
    (p+t)%13=11 := by
  have u : ∀ i : Fin 13,(∀ j : Fin 13,ground i.val j.val=ground 11 j.val) → i.val=11 := by
    decide +kernel
  apply u ⟨(p+t)%13,by omega⟩
  intro j
  have w := ((Ancestry.wall l q) j.val).symm.trans (h.shore j.val)
  simp only [ground,field,Nat.mod_mod] at w ⊢
  exact w

theorem short (l : Lower x d p) (q : Quiet x d t) (h : Poll.Input (run x t) d a b c)
    (v : vote a b c=true) :
    t≤5 ∧ (t=5 → (a,b,c)=(false,true,true)) := by
  have u := deadline l q (phase l q h) (read h) ((ballot ..).mpr v)
  refine ⟨Nat.le_trans u.1 u.2,fun z => ?_⟩
  subst t
  have w : ∀ a b c : Bool, vote a b c=true → 5≤limit (index a b c) →
      (a,b,c)=(false,true,true) := by decide
  exact w _ _ _ v u.1

def firstDiff (x : Nat) := ((List.range 41).find? x.testBit).getD 41

set_option maxHeartbeats 2000000 in
private theorem separation : ∀ m n : Vote,∀ u : Fin 6,passes m → ¬passes n →
    2≤u.val → u.val≤limit m → u.val≤limit n →
    let v := value m u.val
    let w := value n u.val
    let diff := v ^^^ w
    let i := firstDiff diff
    let j := firstDiff (diff &&& (diff-1))
    i<j ∧ j<width u.val ∧ v.testBit i≠w.testBit i ∧ v.testBit j≠w.testBit j := by
  decide +kernel

theorem separated (l : Lower x d p) (k : Lower y d p) (q : Quiet x d t) (r : Quiet y d t)
    (h : Poll.Input (run x t) d a b c) (j : Poll.Input (run y t) d e f g)
    (v : vote a b c=true) (w : vote e f g=false) (u : 2≤t) :
    ∃ s z : Int,s<z ∧ x s≠y s ∧ x z≠y z := by
  have bnd : t≤6 := Nat.le_trans (short l q h v).1 (by decide)
  obtain ⟨m1,m2⟩ := forced l q (phase l q h) (read h) bnd (Nat.le_refl _)
  obtain ⟨n1,n2⟩ := forced k r (phase k r j) (read j) bnd (Nat.le_refl _)
  rw [Nat.sub_self,run] at m2 n2
  have g0 := separation _ _ ⟨t,by have := (short l q h v).1;omega⟩
    ((ballot ..).mpr v) (fun z => Bool.false_ne_true (w.symm.trans ((ballot ..).mp z))) u m1 n1
  dsimp only at g0
  let y0 := value (index a b c) t ^^^ value (index e f g) t
  let s := firstDiff y0
  let z := firstDiff (y0 &&& (y0-1))
  have a0 : s<z := g0.1
  have b0 : z<width t := g0.2.1
  refine ⟨d+1+↑s,d+1+↑z,by omega,?_,?_⟩
  · rw [←m2 _ (by omega),←n2 _ (by omega)]
    exact g0.2.2.1
  rw [←m2 _ b0,←n2 _ b0]
  exact g0.2.2.2

theorem single (l : Lower x d p) (k : Lower y d p) (q : Quiet x d t) (r : Quiet y d t)
    (h : Poll.Input (run x t) d a b c) (j : Poll.Input (run y t) d e f g)
    (v : vote a b c=true) (w : vote e f g=false) {z : Int}
    (edit : ∀ i,i≠z → x i=y i) : t≤1 := by
  by_cases u : 2≤t
  · obtain ⟨i,j,b,c,d⟩ := separated l k q r h j v w u
    by_cases t : i=z
    · exact False.elim (d (edit j (by omega)))
    exact False.elim (c (edit i t))
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot
