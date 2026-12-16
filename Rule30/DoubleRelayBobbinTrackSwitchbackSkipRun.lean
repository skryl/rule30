import Rule30.DoubleRelayBobbinTrackSwitchbackSkipGate

/-! Read the next live question using only a stationary column.
The path's block indices are selected inside the run. -/
namespace Rule30.TrackChime.Switchback.Fork.Skip
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

structure Visit where
  tick : Nat
  slot : Nat
  pin : Bool

def answer (x : Row) (f : Visit) := run x f.tick (site f.pin)
def report (w : Waits) (x : Row) (f : Visit) :=
  f.tick+announced w f.slot f.pin (answer x f)
def move (w : Waits) (x : Row) (f : Visit) : Visit :=
  ⟨f.tick+interval w f.slot f.pin (answer x f),advance f.slot (answer x f),answer x f⟩
def path (w : Waits) (x : Row) (j : Nat) (b : Bool) : Nat → Visit
  | 0 => ⟨0,j,b⟩
  | n+1 => move w x (path w x j b n)

variable {w : Waits} {j t u : Nat} {d v r : Bool}

theorem advances (w : Waits) (x : Row) (f : Visit) :
    f.slot < (move w x f).slot ∧
    f.tick+147220+66441*w f.slot ≤ (move w x f).tick := by
  have g := separation w f.slot f.pin
  simp only [move]
  have a := (layout f.pin).2.2
  have r : 147220+66441*w f.slot ≤ interval w f.slot f.pin true := by
    simp only [interval,anchor,delay,pre,due,if_true];omega
  cases answer x f <;> simp only [advance,Bool.false_eq_true,if_neg,not_false_eq_true,if_false,if_true] <;> omega

theorem aligned (w : Waits) (x : Row) (f : Visit) :
    f.tick+44115≤report w x f ∧
    report w x f+lead (answer x f)=(move w x f).tick ∧
    report w x f<(move w x f).tick := by
  have u := ahead (answer x f)
  simp only [move,interval,report,announced]
  have p : 21072≤Fork.start (answer x f) := by cases answer x f <;> decide
  have q : 23043≤anchor w f.slot f.pin (answer x f) := by
    unfold anchor delay duration pre
    split <;> omega
  omega

theorem entered (a : Open w j x b) (n : Nat) :
    let f := path w x j b n
    Open w f.slot (run x f.tick) f.pin := by
  induction n with
  | zero => exact a
  | succ n ih =>
    simp only [path,move,run_add]
    exact again ih

theorem rising (w : Waits) (x : Row) (j : Nat) (b : Bool) (n : Nat) :
    j+n≤(path w x j b n).slot ∧ n≤(path w x j b n).tick := by
  induction n with
  | zero => exact ⟨by simp [path],by simp [path]⟩
  | succ n ih =>
    have := advances w x (path w x j b n)
    rw [path]
    omega

theorem coverage (w : Waits) (x : Row) (j : Nat) (b : Bool) (t : Nat) :
    ∃n,(path w x j b n).tick ≤ t ∧ t < (path w x j b (n+1)).tick := by
  induction t with
  | zero =>
    have p := (rising w x j b 1).2
    exact ⟨0,Nat.le_refl 0,p⟩
  | succ t ih =>
    obtain ⟨n,p,q⟩ := ih
    by_cases e : t+1 < (path w x j b (n+1)).tick
    · exact ⟨n,by omega,e⟩
    have k := advances w x (path w x j b (n+1))
    exact ⟨n+1,by omega,by rw [path];omega⟩

theorem readAt (a : Open w j x b) (d : Bool) (n : Nat) (v : Bool)
    (p : (path w x j b n).tick ≤ t) (q : t < (path w x j b (n+1)).tick) :
    Heard d x t v ↔ t=report w x (path w x j b n) ∧ answer x (path w x j b n)=v := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [path,move] at q
  rw [Heard,mark,Nat.add_assoc,Beacon.Long.shift,Beacon.Long.shift]
  simp only [answer] at q
  exact (heard (entered a n) d (Nat.lt_of_add_lt_add_left q) v).trans (by
    simp only [report,answer,Nat.add_left_cancel_iff,eq_comm (a:=v)])

theorem identify (a : Open w j x b) (d : Bool) (t : Nat) (v : Bool) :
    Heard d x t v ↔ ∃n,t=report w x (path w x j b n) ∧ answer x (path w x j b n)=v := by
  constructor
  · obtain ⟨n,p,q⟩ := coverage w x j b t
    exact fun h=>⟨n,(readAt a d n v p q).mp h⟩
  rintro ⟨n,rfl,rfl⟩
  have g := aligned w x (path w x j b n)
  exact (readAt a d n _ (by omega) g.2.2).mpr ⟨rfl,rfl⟩

theorem later (w : Waits) (x : Row) (j : Nat) (b : Bool) (s : n<m) :
    report w x (path w x j b n)+44115 ≤ report w x (path w x j b m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have p := aligned w x (path w x j b m)
    have q := aligned w x (move w x (path w x j b m))
    rw [path]
    by_cases u : n=m
    · subst n;omega
    have := ih (by omega)
    omega

theorem following (a : Open w j x b) (d : Bool) (n : Nat) :
    NextPair d x (report w x (path w x j b n)) (report w x (path w x j b (n+1)))
      (answer x (path w x j b (n+1))) := by
  refine ⟨?_,(identify a _ _ _).mpr ⟨_,rfl,rfl⟩,?_⟩
  · have := later w x j b (show n<n+1 by omega);omega
  intro k z l h g
  obtain ⟨m,rfl,_⟩ := (identify a d _ _).mp g
  by_cases e : m<n
  · have := later w x j b e;omega
  by_cases f : n+1<m
  · have := later w x j b f;omega
  rcases (show m=n ∨ m=n+1 by omega) with rfl|rfl <;> omega

theorem echo (a : Open w j x b) (h : Heard d x t v) :
    (∃i,Open w i (run x (t+lead v)) v) ∧
      ∃u,NextPair d x t u (sampleAt x t v) := by
  obtain ⟨n,rfl,rfl⟩ := (identify a _ _ _).mp h
  rw [sampleAt,(aligned w x (path w x j b n)).2.1]
  exact ⟨⟨_,entered a (n+1)⟩,⟨_,following a d n⟩⟩

theorem decoded (a : Open w j x b) (h : Heard d x t v)
    (g : NextPair d x t u r) : r=sampleAt x t v := by
  obtain ⟨s,p⟩ := (echo a h).2
  have e : s=u := by
    by_cases l : s<u
    · exact False.elim (g.2.2 _ _ p.1 l p.2.1)
    by_cases l : u<s
    · exact False.elim (p.2.2 _ _ g.1 l g.2.1)
    omega
  subst s
  obtain ⟨i,l,rfl⟩ := (identify a _ _ _).mp g.2.1
  obtain ⟨k,f,z⟩ := (identify a _ _ _).mp p.2.1
  by_cases m : i<k
  · have := later w x j b m;omega
  by_cases m : k<i
  · have := later w x j b m;omega
  exact (show i=k by omega) ▸ z

end Rule30.TrackChime.Switchback.Fork.Skip
