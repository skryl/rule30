import Rule30.TrackFlagGate

/-! Three literal stationary sites. Site 17 supplies data.
Site 18 is a mandatory heartbeat. Site 11 remembers every earlier admitted high. -/
namespace Rule30.TrackFlag
open TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready span code place placed repeating limit)
open ForwardLoom.B75.Diagonal (encode sample data)
open TrackChime.Trio (State)
open TrackChime.Cycle (Active)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2400000

namespace Schedule

def period (q : Nat) := 2*q+1
def round (q : Nat) := 1048576*period q
def on (q m : Nat) := decide (m%period q=2*q)
def grant (q : Nat) (x : Row) (m : Nat) := on q m && data x m

def layers (q m : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => slot (on q m) (layers q (m+1) k)

def control (q m : Nat) : Row := fun j =>
  if j<0 then layers q m ((-j).toNat/1048576+1) j else false

def Armed (q : Nat) (x : Row) := Ready x (control q 0) (encode 0)

def reg (q : Nat) (x : Row) : Nat → State
  | 0 => 0
  | n+1 => advance (reg q x n) (grant q x n)

variable {q : Nat} {x : Row} {m n t : Nat}

theorem stable (q m i k : Nat) (j : Int) (l : j<0)
    (a : -j≤1048576*↑i) (b : -j≤1048576*↑k) :
    layers q m i j=layers q m k j := by
  induction i generalizing m k j with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,layers]
      apply same l
      intro u hj f
      exact ih _ _ _ f (by omega) (by omega)

theorem released (q m : Nat) :
    Routing.Op.LeftEq (control q m) (slot (on q m) (control q (m+1))) := by
  intro j l
  rw [control,if_pos l,layers]
  apply same l
  intro u hj f
  rw [control,if_pos f]
  exact stable _ _ _ _ _ f (by omega) (by omega)

theorem visit (g : Armed q x) (m : Nat) :
    Ready (run x (1048576*m)) (control q m) (encode (reg q x m)) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg,grant,data,run_add]
    exact step (on:=on q m) (s:=reg q x m) ⟨ih.base.trans (released q m),ih.word⟩

theorem loaded (g : Armed q x) (m : Nat) :
    Ready (run x (1048576*m)) (slot (on q m) (control q (m+1))) (encode (reg q x m)) :=
  ⟨(visit g m).base.trans (released q m),(visit g m).word⟩

theorem periodic (q m : Nat) : control q (m+period q)=control q m := by
  have a (n j : Nat) : layers q (j+period q) n=layers q j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      have e : on q (j+period q)=on q j := by rw [on,on,Nat.add_mod_right]
      rw [layers,layers,e,show j+period q+1=j+1+period q by omega,ih]
  funext j
  rw [control,control,a]

theorem west (g : Armed q x) (i : Int) (h : i<0) : run x (round q) i=x i := by
  have e := (visit g (period q)).base i h
  rw [show control q (period q)=control q 0 by simpa using periodic q 0] at e
  exact e.trans (g.base i h).symm

theorem exterior (q : Nat) :
    ∃a z,0<z ∧ a+z≤limit (round q) (round q) ∧ Birch.Exterior (control q 0) a z := by
  have z : Armed q (place (control q 0) (encode 0)) := placed _ _
  apply repeating (i:=encode 0) (by unfold round period;omega) (by omega)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact (west z _ l).trans (z.base _ l)

theorem decoded (g : Armed q x) (m : Nat) :
    run x (1048576*m) 18=decide ((reg q x m).val%2=1) ∧
    run x (1048576*m) 11=decide (2≤(reg q x m).val) := by
  have checks : ∀s : State,18<span (encode s) ∧
      (code (encode s)).testBit 18=decide (s.val%2=1) ∧
      (code (encode s)).testBit 11=decide (2≤s.val) := by decide +kernel
  obtain ⟨l,a,b⟩ := checks (reg q x m)
  exact ⟨((visit g m).word 18 l).symm.trans a,((visit g m).word 11 (by omega)).symm.trans b⟩

theorem change (s : State) (b : Bool) :
    (advance s b).val%2=(s.val+1)%2 ∧
    (2≤(advance s b).val ↔ 2≤s.val ∨ b=true) := by decide +revert +kernel

theorem status (q : Nat) (x : Row) (m : Nat) :
    (reg q x m).val%2=m%2 ∧ (2≤(reg q x m).val ↔ ∃n,n<m ∧ grant q x n=true) := by
  induction m with
  | zero =>
    rw [reg]
    simp
  | succ m ih =>
    rw [reg,(change ..).1,(change ..).2,ih.2]
    refine ⟨by omega,?_⟩
    constructor
    · rintro (⟨n,h,u⟩|u)
      · exact ⟨n,by omega,u⟩
      exact ⟨m,by omega,u⟩
    rintro ⟨n,h,u⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · exact Or.inr u
    exact Or.inl ⟨n,l,u⟩

theorem station (g : Armed q x) (m : Nat) :
    run x (1048576*m) 18=decide (m%2=1) ∧
    (run x (1048576*m) 11=true ↔ ∃n,n<m ∧ grant q x n=true) := by
  rw [(decoded g m).1,(decoded g m).2,(status q x m).1,decide_eq_true_eq]
  exact ⟨rfl,(status q x m).2⟩

theorem active (g : Armed q x) : Active x (round q) := by
  refine ⟨by unfold round period;omega,west g,?_⟩
  intro n
  refine ⟨18,by decide,by unfold round period;omega,?_⟩
  rw [←Nat.mul_succ,round,Nat.mul_assoc,Nat.mul_assoc,(station g _).1,(station g _).1]
  have f (m : Nat) : period q*m%2=m%2 := by
    rw [Nat.mul_mod,show period q%2=1 by unfold period;omega,Nat.one_mul,Nat.mod_mod]
  rw [f,f]
  by_cases h : n%2=1
  · rw [decide_eq_true h,decide_eq_false (by omega)]
    decide
  rw [decide_eq_false h,decide_eq_true (by omega)]
  decide

theorem watch (g : Armed q x) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔ reg q x m=3 ∧ u=15679 := by
  have b := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact detector (loaded g m) b _ l

theorem sensor (g : Armed q x) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+15679 ∧ m%2=1 ∧ ∃n,n<m ∧ grant q x n=true := by
  have fired (m : Nat) :
      reg q x m=3 ↔ m%2=1 ∧ ∃n,n<m ∧ grant q x n=true := by
    rw [←(status q x m).2,←(status q x m).1]
    exact (show ∀s : State,s=3 ↔ s.val%2=1 ∧ 2≤s.val by decide) _
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,(fired _).mp p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨(fired _).mpr p,rfl⟩

theorem detects (g : Armed q x) (dense : Bool) (start : Nat) :
    (∃t≥start,test count dense x t) ↔ ∃n,grant q x n=true := by
  constructor
  · rintro ⟨t,_,a⟩
    obtain ⟨_,_,_,n,_,u⟩ := (sensor g dense t).mp a
    exact ⟨n,u⟩
  rintro ⟨n,u⟩
  let m := 2*(start+n)+1
  exact ⟨1048576*m+15679,by unfold m;omega,
    (sensor g dense _).mpr ⟨m,rfl,by unfold m;omega,n,by unfold m;omega,u⟩⟩

end Schedule

abbrev Armed := Schedule.Armed 0
abbrev control := Schedule.control 0 0

variable {x : Row}

theorem active (g : Armed x) : Active x 1048576 := Schedule.active g

theorem alwaysOn (x : Row) (m : Nat) : Schedule.grant 0 x m=data x m := by
  simp [Schedule.grant,Schedule.on,Schedule.period,Nat.mod_one]

theorem station (g : Armed x) (m : Nat) :
    run x (1048576*m) 18=decide (m%2=1) ∧
    (run x (1048576*m) 11=true ↔ ∃n,n<m ∧ run x (1048576*n+13577) 17=true) := by
  simpa only [alwaysOn,data] using Schedule.station g m

theorem sensor (g : Armed x) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+15679 ∧ m%2=1 ∧ ∃n,n<m ∧ data x n=true := by
  simpa only [alwaysOn] using Schedule.sensor g dense t

theorem detects (g : Armed x) (dense : Bool) (start : Nat) :
    (∃t≥start,test count dense x t) ↔ ∃n,data x n=true := by
  simpa only [alwaysOn] using Schedule.detects g dense start

end Rule30.TrackFlag
