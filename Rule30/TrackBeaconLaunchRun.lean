import Rule30.TrackBeaconLaunchTape

/-!
One input-independent observation of an ordinary orbit at all generation
boundaries. The observer supplies a growing window and large dates.
The fixed alarm is checked separately at *every* tick. The single edit
matches the 01 branch at every generation from its first Y word onward.
-/
namespace Rule30.TrackBeaconLaunch
open DoubleRelay.Bobbin
open TrackBeaconGrowth (Trial select active)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def late (n : Nat) (y : Bool) (x : Row) : State :=
  let probe := fun i : Nat => x (13+↑(time n y)-↑i)
  ⟨Weave.slot (probe (if y then 14 else 19)),
    if probe 58 then
      (List.range n).flatMap (fun i => (pins y).map (fun j => probe (slot i y j)))
    else []⟩

def kind (m : Nat) := decide (m%2=1)
def size (m : Nat) := 2^(m/2+1)
def clock : Nat → Nat
  | 0 => 0
  | 1 => 7
  | m+2 => if m=0 then 37 else time (size m) (kind m)

def decode : Nat → Row → State
  | 0 => load
  | 1 => intermediate
  | m+2 => if m=0 then next else late (size m) (kind m)

theorem even (k : Nat) :
    size (2*k)=2^(k+1) ∧ kind (2*k)=false ∧
    size (2*k+1)=2^(k+1) ∧ kind (2*k+1)=true := by
  simp only [size,kind,show 2*k/2=k by omega,show (2*k+1)/2=k by omega,
    decide_eq_true (show (2*k+1)%2=1 by omega),decide_eq_false (show ¬2*k%2=1 by omega)]
  simp

theorem increasing (j : Nat) : clock j<clock (j+1) := by
  match j with
  | 0 | 1 => decide
  | m+2 =>
    rw [show m+2+1=m+1+2 by omega,clock,clock,if_neg (by omega : m+1≠0)]
    obtain ⟨k,h⟩ : ∃ k, m=2*k ∨ m=2*k+1 := ⟨m/2,by omega⟩
    obtain ⟨u,v,w,z⟩ := even k
    obtain ⟨l,r,s⟩ := dates (2^(k+1)) (Nat.two_pow_pos _)
    rcases h with rfl|rfl
    · rw [u,v,w,z]
      split
      · exact Nat.lt_trans l r
      exact r
    rw [if_neg (by omega),w,z,show 2*k+1+1=2*(k+1) by omega,
      (even _).1,(even _).2.1,Nat.pow_succ 2 (k+1),←s]
    omega

theorem reads (c : Trial) (n : Nat) (y : Bool) :
    late n y (run (board c) (time n y-7))=view c n y := by
  have f (i : Nat) :
      run (board c) (time n y-7) (13+↑(time n y)-↑i)=sample c y (width n y) i := by
    rw [sample,time,Nat.add_sub_cancel_left]
    congr 1
    omega
  have g := funext f
  unfold late
  rw [g]
  rfl

theorem index (m : Nat) : 2*(m/2)+(kind m).toNat=m := by
  unfold kind
  by_cases h : m%2=1
  · rw [decide_eq_true h,Bool.toNat_true];omega
  rw [decide_eq_false h,Bool.toNat_false];omega

theorem aligned (c : Trial) (j : Nat) :
    decode (j+1) (run (board c) (clock (j+1)-7))=
      Code.epoch (source (left c) (right c)) (j+1) := by
  match j with
  | 0 => exact (installed c).trans (first _ _).symm
  | m+1 =>
    rw [decode,clock]
    by_cases h : m=0
    · subst m
      exact (crossed c).trans ((second _ _).symm.trans
        (congrArg Code.pass (first _ _).symm))
    rw [if_neg h,if_neg h,reads,size,observed_config,
      ←rounds, index,show 2+m=m+1+1 by omega]

def read (x : Row) (j : Nat) := decode j (run x (clock j))

theorem tape (a b : Bool) (j : Nat) :
    read (code.row [a,b]) j=Code.epoch (source a b) j := by
  rw [read,install]
  cases j with
  | zero => exact loaded _ _
  | succ j =>
    have l : 7≤clock (j+1) := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j ih => exact Nat.le_trans ih (Nat.le_of_lt (increasing (j+1)))
    have h := aligned (select a b) j
    obtain ⟨s,p,q,_⟩ := real a b
    rwa [s,p,q,←run_add,Nat.add_sub_of_le l] at h

theorem all (a b : Bool) :
    let x := code.row [a,b]
    (alarm.eventually x ↔ Halts CTS.next CTS.halted (source a b)) ∧
    (∀ j,read x j=Code.epoch (source a b) j) ∧
    (∀ j,read x (j+1)=Code.pass (read x j)) ∧
    (∀ t,alarm.fires (run x t) → clock 2<t ∧ (read x 2).tape=[]) := by
  refine ⟨detects _ _,tape a b,fun j => by rw [tape,tape,Code.epoch],?_⟩
  intro t f
  have e := (halt _ _).mp ((detects _ _).mp ⟨t,f⟩)
  have p : clock 2=37 := rfl
  rw [p,tape,show 2=2+0 by rfl,stopped _ _ e]
  refine ⟨?_,rfl⟩
  have l := range (select a b)
  rw [(real _ _).2.2.2,e] at l
  have q := l.resolve_right (by decide)
  rw [install] at f
  by_cases h : t≤7+delay (select a b)
  · have g := (before _ _ _ h).mp f
    omega
  omega

theorem single_edit :
    board (select true true) 6=true ∧ board 4 6=false ∧
    (∀ j : Int, j≠6 → board 4 j=board (select true true) j) ∧
    (∀ j, decode (j+1) (run (board 4) (clock (j+1)-7))=
          read (code.row [false,true]) (j+1)) ∧
    (∀ t≤74, alarm.fires (run (board 4) t) ↔ t=74) ∧
    ¬alarm.eventually (board (select true true)) := by
  refine ⟨(entry_bits _).2.1,rfl,fun j h => by rw [edit,if_neg h],?_,?_,?_⟩
  · intro j
    rw [aligned,tape]
    rfl
  · intro t h
    rw [earliest 4 t h]
    exact ⟨And.left,fun e => ⟨e,rfl⟩⟩
  rw [exact]
  decide

end Rule30.TrackBeaconLaunch
