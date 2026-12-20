import Rule30.TrackSpoolSchedule

/-! A single observation rule for three initial tapes. All pass indices
through exhaustion use exactly the same clock, origin and capacities.
The live branch runs for every pass. The repeated suffix is supplied
by the scheduled observer, so this does not realize general queue
growth or autonomy of the clock. -/
namespace Rule30.TrackSpool.Window
open DoubleRelay.Bobbin Frame
set_option Elab.async false
set_option maxRecDepth 4000

def focus (z : Int) (k : Nat) := z+↑(250*k)
def ticks (k : Nat) (y : Bool) := 375*k+if y then 367 else 0
def capacity (k : Nat) := 2^k-1
def sample (x : Row) (z : Int) (k : Nat) (y : Bool) :=
  let w := run x (ticks k y)
  if y then yTape w (focus z k+367) (capacity k) else xTape w (focus z k) (capacity k)

theorem same (z : Int) (k : Nat) :
    run (start z grow) (375*k)=before (focus z k) grow := by
  rw [live,Pulse.travel,before,show delay grow=0 from rfl,run,live]
  funext i
  rw [Pulse.base,Pulse.base,focus]
  apply decide_eq_decide.mpr
  omega

theorem full (z : Int) : extraX (before z grow) (origin z grow)=allX true := by
  simp only [before,delay,run,origin,shift,Int.natCast_zero,Int.add_zero,live,extraX,
    Pulse.base,allX,Prod.mk.injEq,decide_eq_true_eq]
  omega

theorem unbounded (z : Int) (k : Nat) (y : Bool) :
    sample (start z grow) z k y=Code.epoch source (2*k+y.toNat) := by
  have h : stage (capacity k) grow=prepared (2^k) := by
    have e : stage (capacity k) grow=prepared (capacity k+1) := rfl
    rw [e,capacity,Nat.sub_add_cancel (Nat.two_pow_pos k)]
  have ok : valid (capacity k) grow := Or.inl rfl
  have a := started (focus z k) grow (capacity k) ok
  have b := halfway (focus z k) grow (capacity k) ok
  rw [h] at a b
  have p : origin (focus z k) grow=focus z k := by simp [origin,shift]
  have gx := beforeStock (focus z k) grow
  have hx := full (focus z k)
  have gy := generatedStock (focus z k) grow
  have hy : extraY (generated (focus z k) grow) (origin (focus z k) grow+367)=allY true :=
    yOccupancy _ _
  rw [p] at a b gx hx gy hy
  cases y
  · simp only [sample,ticks,Bool.false_eq_true,↓reduceIte,Nat.add_zero,Bool.toNat_false]
    rw [same,fullX gx hx,a,even]
  simp only [sample,ticks,↓reduceIte,Bool.toNat_true]
  rw [run_add,same,←generated,fullY gy hy,b,Code.epoch,even]

theorem openingSamples (z : Int) (u : Frame) (l : u≠again) :
    sample (start z u) z 0 false=stage 0 u ∧
    sample (start z u) z 0 true=Code.pass (stage 0 u) ∧
    sample (start z u) z 1 false=Code.pass (Code.pass (stage 0 u)) := by
  have h := passes z u 0 (Or.inr rfl)
  have e : origin z u=z := by cases u <;> first | contradiction | simp [origin,shift]
  have d : delay u=0 := by cases u <;> first | rfl | contradiction
  rw [e] at h
  simp only [before,generated,result,d,show ∀x : Row,run x 0=x from fun _ => rfl] at h
  simp only [sample,ticks,focus,capacity,Bool.false_eq_true,↓reduceIte,Nat.mul_zero,
    Nat.mul_one,Int.natCast_zero,Int.add_zero,Nat.zero_add,Nat.add_zero,
    show 2^0-1=0 by decide,show 2^1-1=1 by decide,smallY,smallX _ _ 0 (by decide),
    smallX _ _ 1 (by decide)]
  exact h

theorem closingSamples (z : Int) :
    sample (start z stop) z 1 true=Code.pass singleton ∧
    sample (start z stop) z 2 false=Code.pass (Code.pass singleton) := by
  have h := halfway z again 0 (Or.inr rfl)
  have g := (passes z again 0 (Or.inr rfl)).2.2
  rw [←lastY] at h
  rw [show 0*2+1=1 from rfl,←lastX] at g
  have a : origin z again=z+250 := rfl
  have b : before z again=run (start z stop) 375 := rfl
  rw [generated,a,b,←run_add] at h
  rw [result,a,b,←run_add,Int.add_assoc] at g
  exact ⟨h,g⟩

def frame : Option Bool → Frame
  | some true => grow
  | some false => stop
  | none => one
def program (cmd : Option Bool) := stage 0 (frame cmd)
def input (z : Int) (cmd : Option Bool) := start z (frame cmd)
def through : Option Bool → Nat → Prop
  | some true,_ => True
  | some false,n => n≤4
  | none,n => n≤2

theorem orbit (z : Int) (cmd : Option Bool) (k : Nat) (y : Bool)
    (h : through cmd (2*k+y.toNat)) :
    sample (input z cmd) z k y=Code.epoch (program cmd) (2*k+y.toNat) := by
  have a := openingSamples z (frame cmd) (by cases cmd with
    | none => decide
    | some b => cases b <;> decide)
  have b := closingSamples z
  match cmd with
  | some true => exact unbounded z k y
  | none =>
    simp only [through] at h
    cases y <;> simp only [Bool.toNat_true,Bool.toNat_false] at h
    · rcases show k=0 ∨ k=1 by omega with rfl|rfl
      · exact a.1
      exact a.2.2
    have e : k=0 := by omega
    subst k;exact a.2.1
  | some false =>
    simp only [through] at h
    cases y <;> simp only [Bool.toNat_true,Bool.toNat_false] at h
    · rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
      · exact a.1
      · exact a.2.2
      exact b.2
    rcases show k=0 ∨ k=1 by omega with rfl|rfl
    · exact a.2.1
    exact b.1

theorem actual (z : Int) (cmd : Option Bool) (k : Nat) (y : Bool)
    (h : through cmd (2*k+y.toNat)) :
    sample (input z cmd) z k y=
      iterateSource CTS.next (program cmd) (Code.elapsed (program cmd) (2*k+y.toNat)) := by
  rw [orbit _ _ _ _ h,Code.source]

end Rule30.TrackSpool.Window
