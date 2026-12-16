import Rule30.TrackLyricWestCM2

/-! Exact dilation of complete Queue reports. Adding n whole commands
to the starting ray, with n divisible by the cyclic period, multiplies
every command duration by 8^n. The command count is unchanged. -/
namespace Rule30.TrackLyric.West.Shadow
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1150000
set_option maxRecDepth 1300

variable {p : CTS.Program} {s n k m t : Nat} {a : Bool} {u v w : Word} {x : Row}

def report (p : CTS.Program) := Queue.Report p.size (Queue.data p).length

theorem phase (a : p.size ∣ n) (k : Nat) :
    Queue.phase p (3*(n+k))=Queue.phase p (3*k) := by
  obtain ⟨d,rfl⟩ := a
  apply Fin.ext
  simp only [Queue.phase,Nat.mul_div_cancel_left _ (by decide : 0<3),Nat.mul_add_mod_self_left]

theorem produce (h : p.size ∣ n) (k : Nat) (a : Bool) :
    Queue.production p (3*(n+k)) a=Queue.production p (3*k) a := by
  rw [Queue.production,Queue.production,phase h]

theorem skip (n k : Nat) (a : Bool) :
    Queue.skip (3*(n+k)) a=8^n*Queue.skip (3*k) a := by
  rw [Queue.skip,Queue.skip,Nat.pow_succ 2 (3*(n+k)),Nat.pow_succ 2 (3*k),
    Nat.mul_add,Nat.pow_add,Nat.pow_mul 2 3 n,show (2:Nat)^3=8 by rfl]
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.mul_add,Nat.mul_assoc]

theorem cost (h : p.size ∣ n) (k : Nat) (a : Bool) (v : Word) :
    Queue.cost p (3*(n+k)) a v=8^n*Queue.cost p (3*k) a v := by
  rw [Queue.cost,Queue.cost,skip,produce h,Queue.limit,Queue.limit,
    show 3*(n+k)+3+3*v.length=3*n+(3*k+3+3*v.length) by omega,
    Nat.pow_add,Nat.pow_mul 2 3 n,Nat.mul_add (8^n),Nat.mul_assoc]

theorem advance (p : CTS.Program) (k : Nat) (a : Bool) (v : Word) :
    frame (Queue.install p (3*k) (a::v)) (Queue.ticks (Queue.data p).length
      (Queue.install p (3*k) (a::v)) (Queue.cost p (3*k) a v))=
      Queue.install p (3*(k+1)) (v++Queue.production p (3*k) a) := by
  rw [Queue.ticks,(Queue.hardware ..).1,Nat.mul_succ]
  exact Queue.result ..

theorem ticks (p : CTS.Program) (n k t : Nat) (w : Word) :
    Queue.ticks (Queue.data p).length (Queue.install p (3*(n+k)) w) (8^n*t)=
    8^n*Queue.ticks (Queue.data p).length (Queue.install p (3*k) w) t := by
  rw [Queue.ticks,Queue.ticks,(Queue.hardware ..).1,(Queue.hardware ..).1,Nat.mul_left_comm]

theorem stretch (h : p.size ∣ n) (g : report p x m t) (b : x=Queue.install p (3*k) w) :
    report p (Queue.install p (3*(n+k)) w) m (8^n*t) := by
  unfold report at g ⊢
  induction g generalizing k w with
  | @finish x r f =>
    subst x
    cases w with
    | nil =>
      obtain ⟨_,rfl⟩ := (Queue.last ..).mp f
      rw [←ticks,←skip]
      exact .finish ((Queue.last ..).mpr ⟨rfl,rfl⟩)
    | cons a v =>
      have := ((Queue.step ..).mp f).1
      contradiction
  | @advance x r m u f _ ih =>
    subst x
    cases w with
    | nil =>
      have := ((Queue.last ..).mp f).1
      contradiction
    | cons a v =>
      obtain ⟨_,rfl⟩ := (Queue.step ..).mp f
      rw [Nat.mul_add (8^n),←ticks,←cost h]
      refine .advance ((Queue.step ..).mpr ⟨rfl,rfl⟩) ?_
      rw [advance,produce h,Nat.add_assoc]
      exact ih (k:=k+1) (w:=v++Queue.production p (3*k) a) (advance ..)

theorem scaled (h : p.size ∣ n) (v : Word) (m t : Nat) :
    report p ((Queue.code p).row v) m t ↔ report p (Queue.install p (3*n) v) m (8^n*t) := by
  have u : Queue.State (CTS.initial p v) (Queue.install p (3*n) v) :=
    ⟨3*n,by rw [←Nat.add_zero n,phase h 0];exact Fin.ext (by simp [CTS.initial,Queue.phase]),rfl⟩
  have f {i j} (g : report p ((Queue.code p).row v) i j) :
      report p (Queue.install p (3*n) v) i (8^n*j) :=
    stretch (k:=0) h g (Queue.encoded ..)
  refine ⟨f,fun d => ?_⟩
  obtain ⟨i,j,g⟩ := (Queue.observer p v).mp ((Queue.correct u).mpr ⟨_,_,d⟩)
  obtain ⟨rfl,b⟩ := Queue.unique u (f g) d
  obtain rfl := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<8)) b
  exact g

end Rule30.TrackLyric.West.Shadow
