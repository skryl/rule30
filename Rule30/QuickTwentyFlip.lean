import Rule30.QuickTwentyTable

/-!
A single-site intervention on the marked row selects either
continuation. This uses only the observed payload and the ongoing
controller phase. All bits further to the right are arbitrary.
-/
namespace Rule30.Quick.Twenty
open Decade (packed)
open Pace (Active)

def replace (x : Nat) (b : Bool) := if x.testBit 1=b then x else x ^^^ 2

private theorem bit (x : Nat) (b : Bool) (i : Nat) :
    (replace x b).testBit i = if i=1 then b else x.testBit i := by
  by_cases e : i=1
  · subst i
    cases h : x.testBit 1 <;> cases b <;> simp [replace,h,Nat.testBit_xor] <;> decide
  have f : (2:Nat).testBit i=false :=
    Nat.testBit_two_pow_of_ne (n:=1) (by omega)
  simp [replace,e]
  split <;> simp [f]

theorem same {x y n : Nat} (e : Agree x y n) (b : Bool) :
    Agree (replace x b) (replace y b) n := by
  intro j l
  rw [bit,bit,e _ l]

theorem changed (r : Decade.Rail) (x : Nat) (b : Bool) :
    put (packed r x) b=packed r (replace x b) := by
  funext j
  by_cases neg : j≤0
  · rw [put,if_neg (by omega),packed,packed,if_pos neg,if_pos neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [put,Decade.east,Decade.east,bit]
  split <;> split <;> first | rfl | omega

def remaining (i : Index) : Decade.Schedule := fun t => schedule (stage i+t)
def through (i : Index) (x : Nat) (v : Bool) (t : Nat) :=
  Decade.word (replace x v) (remaining i) t

abbrev Works (i : Index) (x : Nat) (v : Bool) :=
  (through i x v (7-stage i)).testBit 0=false ∧
  (through i x v (8-stage i)).testBit 0=v ∧ (through i x v (8-stage i)).testBit 1=v

private theorem finite : ∀ i : Index, ∀ x : Fin 64, ∀ v : Bool,
    x.val%2^width i=bits i → Works i x.val v := by decide +kernel

variable {i : Index} {x : Nat}

theorem works (e : x%2^width i=bits i) (v : Bool) : Works i x v := by
  let y := x%64
  have h : Agree x y 6 := Agree.truncate x 6
  have g : Agree (replace x v) (replace y v) 6 := by
    intro j hj
    rw [bit,bit,h j hj]
  have l := bounds i
  have r : y%2^width i=bits i := by
    rw [←e]
    exact equal_mod (fun _ q => (h _ (by omega)).symm)
  have a : Agree (through i x v (7-stage i)) (through i y v (7-stage i)) 1 :=
    Decade.agree (n:=1) (t:=7-stage i) (remaining i) (fun _ q => g _ (by omega))
  have b : Agree (through i x v (8-stage i)) (through i y v (8-stage i)) 2 :=
    Decade.agree (n:=2) (t:=8-stage i) (remaining i) (fun _ q => g _ (by omega))
  unfold Works
  rw [a 0 (by decide),b 0 (by decide),b 1 (by decide)]
  exact finite i ⟨y,Nat.mod_lt _ (by decide)⟩ v r

theorem act (e : x%2^width i=bits i) (v : Bool) (t : Nat) (l : stage i+t≤8) :
    run (put (packed (ground (stage i)) x) v) t =
      packed (ground (stage i+t)) (through i x v t) := by
  induction t with
  | zero => exact changed _ _ _
  | succ t ih =>
    rw [run,ih (by omega),←restore (stage i+t),Decade.one]
    · rfl
    unfold Decade.Matches
    by_cases u : stage i+t=7
    · have a := (works e v).1
      rw [show 7-stage i=t by omega] at a
      rw [a]
    simp [pulse,show (stage i+t)%20≠7 by omega,show (stage i+t)%20≠19 by omega]

theorem flip (e : x%2^width i=bits i) (v : Bool) :
    ∃ y, Copies y v ∧
      run (put (packed (ground (stage i)) x) v) (8-stage i)=second y := by
  have l := bounds i
  refine ⟨_,(works e v).2,?_⟩
  rw [act e v _ (by omega),show stage i+(8-stage i)=8 by omega]
  rfl

theorem intervention (h : Active x) (k : Nat) (v : Bool) :
    let j := choose (round x k)
    let z := run (row x) (20*k+stage j)
    ∃ y, Copies y v ∧ run (put z v) (8-stage j)=second y := by
  dsimp only
  have l := bounds (choose (round x k))
  rw [run_add,full h.1,show_at (stable h.1 _) _ (by omega)]
  exact flip (((valid (active h k)).2 _).mpr rfl) v

end Rule30.Quick.Twenty
