import Rule30.TwoReachEastDuplex

/-!
An independent data channel on a five-state execution. The ordinary
raw data wire and program wire use disjoint slots. A causal decoder
recovers all raw data from one stationary site and the prior program.
The same formula prescribes exact stationary readings if desired.
The latter option can require infinitely many nonzero input bits.
-/
namespace Rule30.Two.Reach.East.Duplex
open Feedback.Five
open Feedback.Five.Serial (Input words)
open First.Dense (row)
open Column (east bias)
open Archive (send)

private theorem fold (z : Row) (f : Input) (k : Nat) :
    east z f k=(words f k).foldl send z := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [east,Serial.words_step,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

theorem wake_step (s : State) (a f : Input) (n : Nat) :
    wake s a f (n+1)=(chunk (a n) (f n)).foldl send (wake s a f n) := by
  rw [wake,wake,fold,fold,block,List.foldl_append]

def prediction (s : State) (d : Nat → Nat) (out f : Input) : Nat → Row
  | 0 => Archive.initial s
  | n+1 =>
    let z := prediction s d out f n
    (chunk (out n ^^ bias z (d n)) (f n)).foldl send z

def inverse (s : State) (d : Nat → Nat) (out f : Input) : Input :=
  fun n => out n ^^ bias (prediction s d out f n) (d n)

theorem decoded (s : State) (d : Nat → Nat) (a f : Input) :
    inverse s d (read s d a f) f=a := by
  have e (n : Nat) : prediction s d (read s d a f) f n=wake s a f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [prediction,wake_step,ih,formula];simp
  funext n
  rw [inverse,e,formula]
  simp

theorem encoded (s : State) (d : Nat → Nat) (out f : Input) :
    read s d (inverse s d out f) f=out := by
  have e (n : Nat) : wake s (inverse s d out f) f n=prediction s d out f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [prediction,wake_step,ih,inverse]
  funext n
  rw [formula,e,inverse]
  simp

theorem online (s : State) (d : Nat → Nat) {a b f g : Input} {n : Nat}
    (h : ∀ i, i<n → a i=b i ∧ f i=g i) :
    inverse s d a f n=inverse s d b g n ↔ a n=b n := by
  have e : prediction s d a f n=prediction s d b g n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨u,v⟩ := h n (by omega)
      rw [prediction,prediction,ih (fun i l => h i (by omega)),u,v]
  rw [inverse,inverse,e,Bool.xor_left_inj]

def column (n : Nat) := 198*n+1

theorem raw (s : State) (a f : Input) (n : Nat) :
    read s column a f n=run (row (stream a f) s) (627*n+1) 0 := by
  unfold read column
  rw [show 429*n+(198*n+1)=627*n+1 by omega,
    show -198*(n:Int)-1+↑(198*n+1:Nat)=0 by omega]

theorem stationary (s : State) (a f : Input) :
    inverse s column (fun n => run (row (stream a f) s) (627*n+1) 0) f=a := by
  rw [show (fun n => run (row (stream a f) s) (627*n+1) 0)=read s column a f
    by funext n;exact (raw _ _ _ _).symm,decoded]

/-- Simultaneously prescribe an arbitrary stationary trace and
run a separate ordinary program at the moving packet. -/
theorem fixed_site (s : State) (out f : Input) (n : Nat) :
    let x := row (stream (inverse s column out f) f) s
    run x (627*n+1) 0=out n ∧
    ∀ i : Nat, i<8 → run x (429*n) (i-198*(n:Int))=
      (packet (eval (words f n) s)).testBit i := by
  intro x
  refine ⟨?_,physical s _ f n⟩
  exact (raw s _ _ n).symm.trans (congrFun (encoded s column out f) n)

/-- Alternatively, align each data output at +626 with the end
of its own control block. -/
theorem aligned (s : State) (out f : Input) (n : Nat) :
    let x := row (stream (inverse s (fun _ => 429) out f) f) s
    run x (429*(n+1)) (626-198*↑(n+1:Nat))=out n ∧
    ∀ i : Nat, i<8 → run x (429*(n+1)) (i-198*↑(n+1:Nat))=
      (packet (eval (words f (n+1)) s)).testBit i := by
  intro x
  refine ⟨?_,physical s _ f (n+1)⟩
  have h := congrFun (encoded s (fun _ => 429) out f) n
  rw [read] at h
  rw [Nat.mul_succ,show 626-198*↑(n+1:Nat)= -198*(n:Int)-1+↑(429:Nat) by omega]
  exact h

end Rule30.Two.Reach.East.Duplex
