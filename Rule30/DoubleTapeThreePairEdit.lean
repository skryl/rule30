import Rule30.DoubleTapeThreePairSim

/-! The live branch at any round can be switched from 1 to 0
by clearing only site −2. Both test streams remain intact. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
open Rule30.Two
set_option Elab.async false

open Ruler
variable {g : Gates} {x y : Flags} {n i : Nat} {q : State} {u : Row}

def clear (u : Row) : Row := fun j => if j= -2 then false else u j

theorem single (h : Mode u 1) (j : Int) : clear u j≠u j ↔ j= -2 := by
  by_cases e : j= -2
  · subst j
    have a : u (-2)=true := h.now 0 (by decide)
    simp [clear,a]
  simp [clear,e]

theorem changed (h : Mode u 1) : Mode (clear u) 0 := by
  have low : Fits (clear u) (-2) (width 0) (raw 0) := by
    intro j hj
    change j<2 at hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rfl
    exact (if_neg (by decide : (-2:Int)+↑(1:Nat)≠ -2)).trans (h.now 1 (by decide))
  exact ⟨low,by rw [show age 0=0 from rfl,Ruler.origin];exact low⟩

theorem Ready.edit (h : Ready u g x y 1 n) : Ready (clear u) g x y 0 n := by
  refine ⟨?_,changed h.2⟩
  intro j lo
  rw [shift,clear,if_neg (by omega)]
  exact h.1 j lo

def drop {A : Type} (f : Nat → A) (i : Nat) : Nat → A := fun j => f (i+j)

theorem shift_script (h : i≤n) (j : Nat) :
    stream g x y n (23*i+j)=stream (drop g i) (drop x i) (drop y i) (n-i) j := by
  by_cases e : j<23*(n-i)
  · rw [stream,stream,if_pos (by omega),if_pos e,
      show (23*i+j)/23=i+j/23 by omega,show (23*i+j)%23=j%23 by omega]
    rfl
  rw [stream,stream,if_neg (by omega : ¬23*i+j<23*n),if_neg e]
  simp only [show (23*i+j<23*n+2)=(j<23*(n-i)+2) by exact propext (by omega),
    show (23*i+j<23*n+4)=(j<23*(n-i)+4) by exact propext (by omega)]

private theorem suffix {s r : Script} {j : Nat} (h : ∀ k, s (j+k)=r k) :
    Finish.load s j n=Finish.load r 0 n := by
  have a (m l : Nat) : Finish.load s (j+l) m=Finish.load r l m := by
    induction m generalizing l with
    | zero => rfl
    | succ m ih => rw [Finish.load,Finish.load,h,Nat.add_assoc,ih]
  exact a n 0

private theorem pass {s : Script} {j k : Nat} (h : Down u (Finish.load s j (k+n))) (m : Mode u q) :
    Down (run u (404*k)) (Finish.load s (j+k) n) := by
  induction k generalizing j u q with
  | zero => rw [Nat.zero_add] at h;exact h
  | succ k ih =>
    rw [Nat.succ_add,Finish.load] at h
    obtain ⟨a,b⟩ := h.send m
    rw [Nat.mul_succ,Nat.add_comm,run_add,show j+(k+1)=j+1+k by omega]
    exact ih a b

theorem Ready.restart (h : Ready u g x y q n) (le : i≤n) :
    Ready (run u (9292*i)) (drop g i) (drop x i) (drop y i) (eval (tables g x y) q i) (n-i) := by
  refine ⟨?_,h.read le⟩
  have a := h.1
  rw [show 23*n+4=23*i+(23*(n-i)+4) by omega] at a
  have b := pass a h.2
  rw [show 404*(23*i)=9292*i by omega,Nat.zero_add,
    suffix (shift_script le)] at b
  exact b

theorem redirect (h : Ready u g x y q n) (le : i≤n) (a : eval (tables g x y) q i=1) :
    let w := run u (9292*i)
    (∀ j, clear w j≠w j ↔ j= -2) ∧
    Ready (clear w) (drop g i) (drop x i) (drop y i) 0 (n-i) := by
  have v := h.restart le
  rw [a] at v
  exact ⟨single v.2,v.edit⟩

theorem legitimate (p : Machine.Plan n) (a b : Nat) :
    let r := (Machine.code p 1).row (Schedule.input a b)
    (∀ j, clear r j≠r j ↔ j= -2) ∧
    (Machine.sim p).Rel ⟨.ready (Schedule.loc n 0) 0,a,b⟩ (clear r) := by
  have h := Machine.prepared p 1 a b
  exact ⟨single h.2,Machine.launched (Ready.edit h)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
