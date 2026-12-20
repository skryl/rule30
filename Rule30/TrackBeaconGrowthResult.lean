import Rule30.TrackBeaconGrowthTape

/-!
One fixed eight-rule table. Each of the four inputs has two independent
letters. The first seven rounds are a source-only calculation. After
that point we identify the whole tape and phase at each generation.
The alarm tests two sites throughout, well before the late observations.
It reports a branch decision, not the end of a physically executed queue.
-/
namespace Rule30.TrackBeaconGrowth
open DoubleRelay.Bobbin
open TrackSpool (machine table many block)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def input (a b : Bool) : Weave.State := (true,[false,a,false,b])
def source (a b : Bool) := Weave.start table (input a b)
def stopped : CTS.Config (Weave.program table) := Weave.start table (false,[])

theorem halt_by_seven (a b : Bool) (e : (a && b)=false) :
    machine.state (input a b) 7=(false,[]) := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem rests (a b : Bool) (e : (a && b)=false) (k : Nat) :
    Code.epoch (source a b) (14+k)=stopped := by
  induction k with
  | zero =>
    change Code.epoch (Weave.start machine.compile (input a b)) (2*7)=_
    rw [Weave.at_round,Weave.Machine.simulated,halt_by_seven _ _ e]
    rfl
  | succ k ih => rw [Nat.add_succ,Code.epoch,ih];rfl

theorem growing (k : Nat) :
    Code.epoch (source true true) (2*k)=TrackSpool.prepared (2^(k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Code.epoch,Code.epoch,ih,TrackSpool.returned,Nat.pow_succ 2 (k+1)]

theorem both (k : Nat) (y : Bool) :
    Code.epoch (source true true) (2*k+y.toNat)=
      ⟨Weave.slot true,many (block y) (2^(k+1))⟩ := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,growing]
    exact TrackSpool.tape _ false
  rw [Bool.toNat_true,Code.epoch,growing]
  exact TrackSpool.tape _ true

theorem never : ¬Halts CTS.next CTS.halted (source true true) := by
  rw [Code.boundary]
  rintro ⟨j,e⟩
  have g (k : Nat) (y : Bool) : (Code.epoch (source true true) (2*k+y.toNat)).tape≠[] := by
    rw [both]
    intro z
    have v := congrArg List.length z
    change (many (block y) (2^(k+1))).length=0 at v
    rw [TrackSpool.width] at v
    exact Nat.ne_of_gt (Nat.mul_pos (by cases y <;> decide) (Nat.two_pow_pos _)) v
  rcases show j=2*(j/2)+false.toNat ∨ j=2*(j/2)+true.toNat by simp;omega with a|a
  · exact g _ false (by rw [←a];exact e)
  exact g _ true (by rw [←a];exact e)

theorem detects (a b : Bool) :
    alarm.eventually (code.row [a,b]) ↔ Halts CTS.next CTS.halted (source a b) := by
  rw [install,eventually]
  constructor
  · intro h
    rw [Code.boundary]
    exact ⟨14+0,by rw [rests _ _ h];rfl⟩
  intro h
  cases a <;> cases b <;> first | rfl | exact (never h).elim

def snapshot (a b : Bool) (k : Nat) (y : Bool) :=
  view (select a b) (2^(k+1)) y

theorem tape (a b : Bool) (k : Nat) (y : Bool) (l : 7≤k ∨ (a && b)=true) :
    snapshot a b k y=Code.epoch (source a b) (2*k+y.toNat) := by
  rw [snapshot,observed_config _ _ _ (Nat.two_pow_pos _),(real _ _).2]
  cases e : (a && b)
  · have s := l.resolve_right (by simp [e])
    rw [show 2*k+y.toNat=14+(2*k+y.toNat-14) by omega,rests _ _ e]
    rfl
  rw [Bool.and_eq_true] at e
  obtain ⟨rfl,rfl⟩ := e
  exact (both k y).symm

theorem link (a b : Bool) (k : Nat) (l : 7≤k ∨ (a && b)=true) :
    snapshot a b k true=Code.pass (snapshot a b k false) ∧
    snapshot a b (k+1) false=Code.pass (snapshot a b k true) := by
  have h : 7≤k+1 ∨ (a && b)=true := l.imp_left (by omega)
  rw [tape _ _ _ _ l,tape _ _ _ _ l,tape _ _ _ _ h,Nat.mul_succ]
  exact ⟨rfl,rfl⟩

theorem actual (a b : Bool) (n : Nat) (y : Bool) (i : Nat) :
    sample (select a b) y (width n y) i =
    run (code.row [a,b]) (time n y) (13+↑(time n y)-↑i) := by
  rw [sample,(real _ _).1,install,time,run_add]
  congr 1
  omega

theorem joint (a b : Bool) (k : Nat) (y : Bool) (h : 7≤k) :
    let z := code.row [a,b]
    (alarm.eventually z ↔ Halts CTS.next CTS.halted (source a b)) ∧
    (alarm.eventually z ↔ run z 2 4=false) ∧
    snapshot a b k y=Code.epoch (source a b) (2*k+y.toNat) ∧
    phase (select a b) (2^(k+1)) y=run z 2 4 := by
  refine ⟨detects a b,?_,tape _ _ _ _ (.inl h),?_⟩
  · rw [install,eventually,andCell]
  rw [install,flag,(real _ _).1]

theorem loss (n : Nat) (y : Bool) :
    alarm.fires (run (edited (run (seed true true) 2)) 6) ∧
    raw (select true true) n y=many (block y) n ∧
    (∀ v∈raw 4 n y,v=false) := by
  exact ⟨cut,live _ _ _ rfl,blank_all _ _ _ rfl⟩

end Rule30.TrackBeaconGrowth
