import Rule30.LampCrossBlock
import Rule30.LampHopFront

/-!
A later change at the receiver cannot erase the leading difference
made by an earlier change. Even when two branches choose different
times for all subsequent writes, the earlier record survives.
-/
namespace Rule30.Quick.LampCross
open LampHop (Front)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def replay (x : Nat) : List Bool → Nat
  | [] => x
  | b::w => replay (block x b) w

variable {x y n : Nat} {j : Int} {u v : Row} {a b : Bool} {s t : List Bool}

theorem moves (f : Front u v j) (n : Nat) :
    Front (run u n) (run v n) (j+↑n) := by
  induction n with
  | zero => simpa only [run,show ((0:Nat):Int)=0 by rfl,Int.add_zero] using f
  | succ n ih =>
    rw [run,run,show j+↑(n+1)=j+↑n+1 by omega]
    exact ih.advance

theorem beyond (p : ∀ i≥j, u i=v i) (n : Nat) :
    ∀ i≥j+↑n, run u n i=run v n i := by
  induction n with
  | zero => simpa only [run,show ((0:Nat):Int)=0 by rfl,Int.add_zero] using p
  | succ n ih =>
    intro i l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem far (h : Ready x) (b : Bool) (l : 7<j) :
    ∀ i≥j+560, row (block x b) i=run (row x) 560 i := by
  let n := arrivalTick x
  have p : ∀ i≥j+↑n, flip (run (row x) n) 7 b i=run (row x) n i := by
    intro i g
    cases b <;> simp [flip,LampLoop.alter,show i≠7 by omega]
  have r : n≤534 := (within h).2.1
  rw [←physical h,copy,show 560=n+(560-n) from (Nat.add_sub_of_le (by omega)).symm]
  intro i g
  have a := beyond p (560-n) i (by omega)
  rw [←run_add] at a
  rw [show n+(560-n)-arrivalTick x=560-n by unfold n;omega]
  exact a

theorem preserved (h : Ready x) (k : Ready y) (l : 7<j)
    (f : Front (row x) (row y) j) (a b : Bool) :
    Front (row (block x a)) (row (block y b)) (j+560) := by
  have z := moves f 560
  refine ⟨?_,?_⟩
  · rw [far h a l _ (by omega),far k b l _ (by omega)]
    exact z.1
  intro i e
  rw [far h a l i (by omega),far k b l i (by omega)]
  exact z.2 _ (by omega)

/-- A changed write controls the stationary result and also leaves
a record at an exact position on this block's last row. -/
theorem recorded (h : Ready x) (e : a≠b) :
    let j : Int := 567-(arrivalTick x:Int)
    33≤j ∧ j≤557 ∧ Front (row (block x a)) (row (block x b)) j := by
  let u := run (row x) (arrivalTick x)
  have p : Front (flip u 7 a) (flip u 7 b) 7 := by
    constructor
    · cases a <;> cases b <;> cases k : u 7 <;> simp_all [flip,LampLoop.alter]
    intro i l
    cases a <;> cases b <;> simp [flip,LampLoop.alter,show i≠7 by omega]
  have c := within h
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  rw [←physical h,←physical h,copy,copy,
    show 567-(arrivalTick x:Int)=7+↑(560-arrivalTick x:Nat) by omega]
  exact moves p _

theorem readyReplay (h : Ready x) (s : List Bool) : Ready (replay x s) := by
  induction s generalizing x with
  | nil => rw [replay];exact h
  | cons a s ih => rw [replay];exact ih (stays h a)

theorem stable (h : Ready x) (k : Ready y) (l : 7<j)
    (f : Front (row x) (row y) j) (r : s.length=t.length) :
    Front (row (replay x s)) (row (replay y t)) (j+560*(s.length:Int)) := by
  induction s generalizing t x y j with
  | nil =>
    cases t
    · simpa only [replay,List.length_nil,show ((0:Nat):Int)=0 by rfl,Int.mul_zero,Int.add_zero] using f
    simp at r
  | cons a s ih =>
    cases t with
    | nil => simp at r
    | cons b t =>
      rw [replay,replay,List.length_cons,
        show j+560*↑(s.length+1)=j+560+560*(s.length:Int) by omega]
      exact ih (stays h a) (stays k b) (by omega) (preserved h k l f a b) (by simpa using r)

/-- Distinct settings are separated forever. The first different
switch determines the rightmost difference. -/
theorem distinguish (h : Ready x) (r : s.length=t.length) (e : s≠t) :
    ∃ j, 33≤j ∧ Front (row (replay x s)) (row (replay x t)) j := by
  induction s generalizing t x with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at r
    | cons b t =>
      have w : s.length=t.length := by simpa using r
      rw [replay,replay]
      by_cases q : a=b
      · subst b
        exact ih (stays h a) w (fun z => e (congrArg (List.cons a) z))
      obtain ⟨l,_,f⟩ := recorded h q
      refine ⟨_,?_,stable (j:=567-(arrivalTick x:Int)) (stays h a) (stays h b) (by omega) f w⟩
      omega

theorem survives (h : Ready x) (r : s.length=t.length) (e : s≠t) :
    ∃ j, 33≤j ∧ ∀ n : Nat,
      Front (run (row (replay x s)) n) (run (row (replay x t)) n) (j+↑n) := by
  obtain ⟨j,l,f⟩ := distinguish h r e
  exact ⟨j,l,moves f⟩

theorem unedited (h : Ready x) (n : Nat) :
    row (replay x (List.replicate n false))=run (row x) (560*n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,replay,ih (stays h false),untouched h,←run_add]
    rw [show 560+560*n=560*(n+1) by omega]

end Rule30.Quick.LampCross
