import Rule30.TwoSixValveNativeNextWalk

/-!
Replace both of the first two command calculations by physical
samples from the load orbit. There is no lookup of the second
record to choose the second command. The samples arrive ahead
of even the first control write.
-/
namespace Rule30.Two.Six.Valve.Native.Next
open Ray.Field (Board)
open Track (Machine)

def Use (s : Board) (b : Bool) (u v : Machine 0) :=
  ∃ p q, Track.Pass s u.port (Grid.block program 0) p ∧
    Track.Flow s (Ray.ROM.length 0) (if b then .third else .stay) p 0 u.first u.digits q ∧
    v=⟨q,0,u.first+u.digits+3,u.digits+1⟩

def Pair (s : Board) (u v w : Machine 0) :=
  Use s (one s u.port.now) u v ∧ Use s (two s u.port.now) v w

variable {x y n : Nat} {u v w : Machine 0} {b : Bool}

theorem arithmetic (x y n : Nat) :
    iterateSource (Two.step program) (state x y) n=state x (y-n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Log.next_step,ih]
    simp only [Two.step,program,state]
    split <;> congr 1 <;> omega

theorem command (r : Track.Reach (board x y) program (state x y) n u)
    {z : Track.Line} (l : Track.Listen (board x y) u.port z) :
    Track.branch (board x y) u.port z program u.pc u.first=
      (0,if n<y then .third else .stay) := by
  have e : Track.Encodes (board x y) u (Pipe.active program (state x y) n) := Track.represented (Loader.calibrated _) (Loader.headed _) r
  have a := Finite.record program (state x y) n
  rw [arithmetic] at a
  rw [e.command _ l]
  unfold Pipe.active
  rw [a.2.1]
  change select _ (digit (Prime.pack x (y-n)) 0) (.decY 0 0)=_
  simp only [select,(Six.first x (y-n)).2,show y-n≠0 ↔ n<y by omega]
  split <;> rfl

theorem uses (r : Track.Reach (board x y) program (state x y) n u)
    (g : b=decide (n<y)) :
    Use (board x y) b u v ↔ Track.Dispatch (board x y) program u v := by
  rw [Use,g]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨_,k,_⟩ := (Track.represented (Loader.calibrated _) (Loader.headed _) r).record
    obtain ⟨z,l⟩ := k.known
    refine ⟨z,l,?_⟩
    rw [command r l]
    exact h
  rintro ⟨z,l,h⟩
  rw [command r l] at h
  exact h

theorem pair (r : Track.Reach (board x y) program (state x y) 0 u) :
    Pair (board x y) u v w ↔ Track.Dispatch (board x y) program u v ∧
      Track.Dispatch (board x y) program v w := by
  rw [Pair,uses r (commands r).1]
  apply and_congr_right
  intro h
  exact uses (Track.Run.more r h) (commands r).2

inductive Run (s : Board) (x y : Nat) : Nat → Machine 0 → Prop where
  | start {u v w : Machine 0} :
      Track.Reach s program (state x y) 0 u → Pair s u v w → Run s x y 0 w
  | next {n : Nat} {u v : Machine 0} :
      Run s x y n u → Track.Dispatch s program u v → Run s x y (n+1) v

theorem equivalent :
    Run (board x y) x y n w ↔ Track.Reach (board x y) program (state x y) (n+2) w := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      cases h with
      | start g e =>
        obtain ⟨a,b⟩ := (pair g).mp e
        exact .more (.more g a) b
    intro h
    cases h with
    | more g b =>
      cases g with
      | more f a => exact .start f ((pair f).mpr ⟨a,b⟩)
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | next g e => exact .more (ih.mp g) e
    intro h
    cases h with
    | more g e => exact .next (ih.mpr g) e

theorem records (x y n : Nat) :
    ∃ w a, Run (board x y) x y n w ∧ Track.Encodes (board x y) w a ∧
      data a.2=digit (Prime.pack x (y-(n+2))) := by
  obtain ⟨w,g⟩ := Track.runs (Loader.calibrated (payload x y)) (Loader.headed _)
    program (state x y) (n+2)
  have h := Track.represented (Loader.calibrated _) (Loader.headed _) g
  refine ⟨w,_,equivalent.mpr g,h,?_⟩
  have a := (Finite.record program (state x y) (n+2)).2.1
  rw [arithmetic] at a
  exact a

end Rule30.Two.Six.Valve.Native.Next
