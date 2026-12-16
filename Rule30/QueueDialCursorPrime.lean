import Rule30.QueueDialCursorRear

/-! Acquire the initial cursor by a series of actual returns of the literal row. No list of ray positions is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
local notation "unitClock" => Portico.unit
def prime (cap : Int) (x : Row) : Nat → Nat → Int → Prop
  | 0,t,i => t=1 ∧ seek cap (frame x t) x i
  | j+1,t,i => ∃u d h,prime cap x j u h ∧ first cap h (frame x u) x d ∧ t=u+d ∧
      seek cap (frame x t) x i

def ready (cap : Int) (x : Row) (j t : Nat) (i : Int) :=
  ∃u d,prime cap x j u i ∧ beats cap i (frame x u) x 2 d ∧ t=u+d

def boot (cap : Int) (x : Row) (j : Nat) (w : Word) (t : Nat) (h r : Int) :=
  ∃u d,ready cap x j u h ∧ push cap h (frame x u) w d r ∧ t=u+d

variable (q : Clock) (z : q.P=1)
include z

theorem frameEq (u : Nat) : frame q.x u=q.row u := by rw [Clock.row,z,Nat.one_mul]

theorem half (j d : Nat) :
    first q.d (q.tap j) (q.row (2^j)) q.x d ↔ d=2^j := by
  let v := 2^j
  have p := Nat.two_pow_pos j
  have e : 2^j+v=2^(j+1) := by rw [Nat.pow_succ,Nat.mul_two]
  have y : first q.d (q.tap j) (q.row (2^j)) q.x v :=
    (template q z ..).mpr ⟨p,by omega,by rw [e];exact Nat.dvd_refl _⟩
  constructor
  · intro h
    rcases Nat.lt_trichotomy d v with g|g|g
    · exact False.elim (y.2.2 _ h.1 g h.2.1)
    · exact g
    exact False.elim (h.2.2 _ y.1 g y.2.1)
  rintro rfl;exact y

theorem acquired (j t : Nat) (i : Int) :
    prime q.d q.x j t i ↔ t=2^j ∧ i=q.tap j := by
  induction j generalizing t i with
  | zero =>
    rw [prime,frameEq q z]
    exact and_congr_right fun e => by rw [e];exact found q 0 (q.change 0) _
  | succ j ih =>
    have e : 2^(j+1)=2^j+2^j := by rw [Nat.pow_succ,Nat.mul_two]
    rw [prime]
    constructor
    · rintro ⟨u,d,h,g,a,l,v⟩
      obtain ⟨rfl,rfl⟩ := (ih ..).mp g
      rw [frameEq q z,half q z] at a
      have f := l.trans ((congrArg (2^j+·) a).trans e.symm)
      rw [f,frameEq q z] at v
      exact ⟨f,(found q _ (q.change _) _).mp v⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨_,_,_,(ih ..).mpr ⟨rfl,rfl⟩,by rw [frameEq q z];exact (half q z ..).mpr rfl,
      e,by rw [frameEq q z];exact (found q _ (q.change _) _).mpr rfl⟩

theorem started (j t : Nat) (i : Int) :
    ready q.d q.x j t i ↔ t=2^(j+2) ∧ i=q.tap j := by
  have f : 2^j+2^j=2^(j+1) := by rw [Nat.pow_succ,Nat.mul_two]
  have g : 2^(j+2)=2^j+(2^j+(2^(j+1)+0)) := by rw [Nat.pow_succ _ (j+1)];omega
  have y (v : Nat) : first q.d (q.tap j) (q.row (2^(j+1))) q.x v ↔ v=2^(j+1) := by
    rw [←q.zero];apply aligned q z;simp
  constructor
  · rintro ⟨u,d,a,s,p⟩
    obtain ⟨rfl,rfl⟩ := (acquired q z ..).mp a
    rw [frameEq q z,beats] at s
    obtain ⟨v,w,h,l,rfl⟩ := s
    rw [(half q z ..).mp h,Gong.relative q z,f,beats] at l
    obtain ⟨m,n,b,k,rfl⟩ := l
    rw [beats] at k
    rw [p,(half q z ..).mp h,(y _).mp b,k,←g]
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨_,_,(acquired q z ..).mpr ⟨rfl,rfl⟩,?_,g⟩
  rw [frameEq q z,beats]
  refine ⟨_,_,(half q z ..).mpr rfl,?_,rfl⟩
  rw [Gong.relative q z,f,beats]
  exact ⟨_,_,(y _).mpr rfl,by rw [beats],rfl⟩

theorem loaded (j : Nat) (w : Word) (t : Nat) (h r : Int) :
    boot q.d q.x j w t h r ↔
      t=release (j+1) w ∧ h=q.tap j ∧ r=q.tap (j+3*w.length) := by
  have e : release (j+1) w=2^(j+2)+2^(j+1)*body w := by
    rw [release,Nat.pow_succ _ (j+1),Nat.mul_add,Nat.add_comm]
  rw [e]
  constructor
  · rintro ⟨u,d,y,g,rfl⟩
    obtain ⟨rfl,rfl⟩ := (started q z ..).mp y
    rw [frameEq q z,pushed q z] at g
    exact ⟨by rw [g.1],rfl,g.2⟩
  rintro ⟨e',rfl,rfl⟩
  exact ⟨_,_,(started q z ..).mpr ⟨rfl,rfl⟩,by rw [frameEq q z];exact (pushed q z ..).mpr ⟨rfl,rfl⟩,e'⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
