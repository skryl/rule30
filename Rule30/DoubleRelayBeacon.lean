import Rule30.DoubleRelayAlternateRun

/-! A label for the last symbol of V. The same permutation is performed
on both branches. Its distinguished value is reached on whichever of
the two final commands actually sees a one. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Beacon
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def exchange (r q : State) : State :=
  if q=0 then r else if q=r then 0 else q

def early (d : Data) := d.v.length+2
def late (d : Data) := span d+2
def finishAt (d : Data) (b : Bool) := if b then late d else early d

def key (d : Data) (p : Nat) : State :=
  if p=early d then 3 else if p=late d then 2 else 0

def code (d : Data) (p : Nat) (q : State) := exchange (key d p) q
def send (d : Data) (n : Nat) (q : State) :=
  code d (atPhase d (n+1)) (step d n (code d (atPhase d n) q))

def signal (d : Data) (b : Bool) (n : Nat) :=
  code d (atPhase d n) (result d b n)

theorem order (d : Data) : 0<early d ∧ early d<late d ∧ late d<turns d := by
  have h := d.pos
  unfold early late turns span;omega

theorem time (d : Data) (b : Bool) :
    0<finishAt d b ∧ finishAt d b<turns d ∧ finishAt d b=(block d b).length+1 := by
  have h := order d
  rw [size]
  cases b <;> simp [finishAt,early,late] at * <;> omega

theorem inverse (d : Data) (p : Nat) (q : State) : code d p (code d p q)=q :=
  (show ∀ r s : State,exchange r (exchange r s)=s by decide) _ _

theorem test (d : Data) (p : Nat) (q : State) : code d p q=0 ↔ q=key d p :=
  (show ∀ r s : State,exchange r s=0 ↔ s=r by decide) _ _

theorem start (d : Data) (q : State) : code d 0 q=q := by
  have h := order d
  rw [code,key,if_neg (by omega),if_neg (by omega)]
  exact (show ∀ s : State,exchange 0 s=s by decide) q

theorem first (d : Data) (g : Good d) (b : Bool) :
    mark d b (early d)=if b then 1 else 3 := by
  cases b
  · rw [early,mark,←material _ _ _ (by unfold span;omega),tape,if_neg (by omega)]
    change digit false (((d.v++[true]).drop d.v.length).head?)=_
    rw [List.drop_left];rfl
  rw [early,mark,line,if_pos rfl,g];rfl

theorem reaches (d : Data) (g : Good d) (b : Bool) (n : Nat) :
    signal d b n=0 ↔ atPhase d n=finishAt d (lane d b n) := by
  have h := order d
  rw [signal,test,key]
  by_cases a : atPhase d n=early d
  · rw [if_pos a,result,a,first d g]
    cases lane d b n <;> simp [finishAt] <;> omega
  rw [if_neg a]
  by_cases v : atPhase d n=late d
  · rw [if_pos v,result,v,late,last]
    cases lane d b n <;> simp [finishAt,late] at * <;> omega
  rw [if_neg v]
  exact iff_of_false (alive d b n).1 (by cases lane d b n <;> simp [finishAt,a,v])

theorem next (d : Data) (g : Good d) (b : Bool) (n : Nat) :
    send d n (signal d b n)=signal d b (n+1) := by
  rw [send,signal,signal,inverse,(advance d g b n).1]

theorem againAt (d : Data) (k n : Nat) :
    send d (k*turns d+n)=send d n := by
  funext q
  rw [send,send,Nat.add_assoc,again,again,step,again];rfl


theorem hit (d : Data) (g : Good d) (b : Bool) (k j : Nat) (u : j<turns d) :
    signal d b (k*turns d+j)=0 ↔ j=finishAt d (swap b k) := by
  rw [reaches d g,again,flat _ _ _ _ u,cycle,atPhase,Nat.mod_eq_of_lt u]

def index (d : Data) (b : Bool) (k : Nat) := k*turns d+finishAt d (swap b k)

theorem hits (d : Data) (g : Good d) (b : Bool) (n : Nat) :
    signal d b n=0 ↔ ∃ k,n=index d b k := by
  constructor
  · intro e
    let k := n/turns d
    let j := n%turns d
    have u : j<turns d := Nat.mod_lt _ (by unfold turns;omega)
    have z : k*turns d+j=n := by rw [Nat.mul_comm];exact Nat.div_add_mod _ _
    rw [←z] at e
    exact ⟨k,by rw [index,←(hit _ g _ _ _ u).mp e,z]⟩
  rintro ⟨k,rfl⟩
  exact (hit _ g _ _ _ (time d _).2.1).mpr rfl

theorem interval (d : Data) (b : Bool) (k : Nat) :
    index d b (k+1)=index d b k+
      (if swap b k then turns d-d.w.length else turns d+d.w.length) := by
  rw [index,index,swap_succ,Nat.succ_mul]
  cases swap b k <;> simp [finishAt,late,early,turns,span] <;> omega

theorem monotone (d : Data) (b : Bool) {k m : Nat} (h : k<m) :
    index d b k<index d b m := by
  have a := (time d (swap b k)).2.1
  have z := Nat.mul_le_mul_right (turns d) h
  rw [Nat.succ_mul] at z
  unfold index;omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Beacon
