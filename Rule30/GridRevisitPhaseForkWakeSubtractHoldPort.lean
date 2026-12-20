import Rule30.GridRevisitPhaseForkWakeSubtractHoldClock

/-!
The on-time register holds (0,c) forever. At positive delays the
first break comes precisely from the lowest nonzero delay digit.
It is a local change between successive pairs on a moving diagonal
measured from launch, with no search over a panel or comparison to k.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
open Arithmetic (Unitriangular Agree)
open TrackSpool.Quotient.Delay hiding blank
open Odometer (blank)
open Loop (port)
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open LampStop.Borrow (localStep)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

def bits (k : Nat) := Lane.lens port 0 0 (seen k)
def data (k t : Nat) : Digit := (bits k (2*t+1),bits k (2*t))
def live (k : Nat) (c : Bool) (t : Nat) := readAt (row k c) (port+1) t
def Break (k : Nat) (c : Bool) (t : Nat) := live k c (t+1)≠live k c t
def stamp (i : Nat) := counter.tap i/2
def offset (i m : Nat) := 2^i+2^(i+1)*m

theorem raw (k : Nat) (c : Bool) :
    Lane.lane (row k c) port 0=bits k := by
  have b : HiddenTile.Strip (row k c) port 0 0 := by intro i l;omega
  rw [Lane.hardware b (by decide : 2*0≤0),west]
  rfl

theorem input (k t : Nat) (c : Bool) :
    readAt (row k c) (port-1) t=data k t := by
  have a := Lane.serial (row k c) port 0 (2*t+1)
  have b := Lane.serial (row k c) port 0 (2*t)
  rw [raw,Lane.sense,if_neg (by omega),Lane.pairs,show (2*t+1)/2=t by omega] at a
  rw [raw,Lane.sense,if_pos (by omega),Lane.pairs,show (2*t)/2=t by omega] at b
  exact Prod.ext a.symm b.symm

theorem initial (k : Nat) (c : Bool) : live k c 0=(false,c) := by
  have z := (ready k c).launch.2
  have h := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at h
  rw [live,readAt,run,Int.natCast_zero,Int.sub_zero,show port+1-1=port by omega]
  exact Prod.ext (h.trans (by cases c<;>decide +kernel))
    ((z 1 (by decide)).trans (by cases c<;>decide +kernel))

theorem advance (k t : Nat) (c : Bool) :
    live k c (t+1)=send (data k t) (live k c t) := by
  unfold live
  rw [localStep,input]

theorem blank_bits : bits 0=blank := by
  have z (t : Nat) (i : Int) (h : i+↑t<port) :
      run (Lane.load port 0 blank) t i=false := by
    induction t generalizing i with
    | zero => rw [run,Lane.load,if_pos (by omega)];rfl
    | succ t ih =>
      rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  funext i
  rw [bits,zero,Lane.lens,Lane.lane,z _ _ (by unfold Lane.site Lane.tick;omega)]
  rfl

theorem hold (c : Bool) (t : Nat) : live 0 c t=(false,c) := by
  induction t with
  | zero => exact initial _ _
  | succ t ih => rw [advance,ih,data,blank_bits];cases c <;> rfl

theorem step (i m : Nat) : Agree (counter.tap i) (bits (offset i m)) blank ∧
    bits (offset i m) (counter.tap i)=true := by
  have law := Lane.law port 0 0
  have q (r : Nat) (h : r<counter.tap i) : bits (2^i) r=bits 0 r := by
    have a := counter.same law 0 i r h
    rw [Nat.zero_add,state,state] at a
    exact a
  have g : bits (2^i) (counter.tap i)=(!bits 0 (counter.tap i)) := by
    have a := counter.flip law 0 i
    rw [Odometer.Clock.sample,Odometer.Clock.sample,Nat.zero_add,state,state] at a
    exact a
  have s (r : Nat) (h : r≤counter.tap i) : bits (offset i m) r=bits (2^i) r := by
    induction m with
    | zero => simp [offset]
    | succ m ih =>
      have l := counter.same law (offset i m) (i+1) r (Nat.lt_of_le_of_lt h (counter.grows i))
      rw [show offset i m+2^(i+1)=offset i (m+1) by
        unfold offset;rw [Nat.mul_succ];omega,state,state] at l
      exact l.trans ih
  rw [blank_bits] at g q
  exact ⟨fun r h=>(s r (by omega)).trans (q r h),(s _ (Nat.le_refl _)).trans g⟩

theorem held (i m : Nat) (c : Bool) (t : Nat) (l : t≤stamp i) :
    live (offset i m) c t=(false,c) := by
  induction t with
  | zero => exact initial _ _
  | succ t ih =>
    have b := (step i m).1
    unfold stamp at l
    rw [advance,ih (by unfold stamp;omega),data,b _ (by omega),b _ (by omega)]
    cases c <;> rfl

theorem even (i m : Nat) (c : Bool) (h : counter.tap i%2=0) :
    (live (offset i m) c (stamp i+1)).2=(!c) := by
  have e : 2*stamp i=counter.tap i := by unfold stamp;omega
  rw [advance,held _ _ _ _ (Nat.le_refl _),data,e,(step i m).2]
  cases c <;> rfl

theorem odd (i m : Nat) (c : Bool) (h : counter.tap i%2≠0) :
    live (offset i m) c (stamp i+1)=(true,c) ∧
    (live (offset i m) c (stamp i+2)).2=(!(data (offset i m) (stamp i+1)).2) := by
  have e : 2*stamp i+1=counter.tap i := by unfold stamp;omega
  have a : live (offset i m) c (stamp i+1)=(true,c) := by
    rw [advance,held _ _ _ _ (Nat.le_refl _),data,e,(step i m).2,(step i m).1 _ (by omega)]
    cases c <;> rfl
  refine ⟨a,?_⟩
  rw [advance,a,send,localRule]
  cases (data (offset i m) (stamp i+1)).2 <;> rfl

theorem first (i m : Nat) (c : Bool) :
    Break (offset i m) c (stamp i) ∧ ∀t,t<stamp i → ¬Break (offset i m) c t := by
  constructor
  · rw [Break,held _ _ _ _ (Nat.le_refl _)]
    by_cases l : counter.tap i%2=0
    · intro e
      have a := even i m c l
      rw [e] at a
      cases c <;> contradiction
    rw [(odd i m c l).1]
    simp
  intro t l
  rw [Break,held _ _ _ _ l,held _ _ _ _ (by omega)]
  simp

theorem factor (k : Nat) (h : 0<k) : ∃i m,k=offset i m := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases z : k%2=1
    · exact ⟨0,k/2,by unfold offset;omega⟩
    obtain ⟨i,m,f⟩ := ih (k/2) (by omega) (by omega)
    have e : offset (i+1) m=2*offset i m := by
      unfold offset
      rw [Nat.mul_add,show 2^(i+1+1)=2*2^(i+1) from Nat.pow_succ',show 2^(i+1)=2*2^i from Nat.pow_succ',Nat.mul_assoc]
    exact ⟨i+1,m,by rw [e,←f];omega⟩

theorem detect (k : Nat) (c : Bool) : (∃t,Break k c t) ↔ 0<k := by
  constructor
  · rintro ⟨t,h⟩
    by_cases z : 0<k
    · exact z
    rw [Break,show k=0 by omega,hold,hold] at h
    exact False.elim (h rfl)
  intro l
  obtain ⟨i,m,rfl⟩ := factor k l
  exact ⟨_,(first i m c).1⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
