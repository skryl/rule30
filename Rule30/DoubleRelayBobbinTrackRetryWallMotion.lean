import Rule30.DoubleRelayBobbinTrackRetryWallRead

/-! The moving observer starts at zero and moves east one site per
tick except at holds. Each next hold is chosen using exactly two
observations before it. Replaying a single observed stream produces
the same movement and all the same outputs. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

abbrev World := Nat → Row

def ray (Y : World) (k : Nat) : Column := fun t => Y t ((↑t:Int)-↑k)

variable (p : CTS.Program) (Y : World)

def visit : Nat → Trigger
  | 0 => ⟨0,none⟩
  | k+1 => (step p (visit k) (ray Y k)).2

def result (k : Nat) := (step p (visit p Y k) (ray Y k)).1
def hold (k : Nat) := start p (visit p Y k)

theorem initial : hold p Y 0=0 := by simp [hold,start,visit]

theorem between (k : Nat) :
    hold p Y k<first p (visit p Y k) ∧ first p (visit p Y k)<second p (visit p Y k) ∧
      second p (visit p Y k)<hold p Y (k+1) := inside p _ _

theorem rises (k : Nat) : hold p Y k+2<hold p Y (k+1) := by
  obtain ⟨a,b,c⟩ := between p Y k
  omega

theorem unbounded (k : Nat) : k≤hold p Y k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := rises p Y k;omega

def lag : Nat → Nat
  | 0 => 0
  | t+1 => if hold p Y (lag t+1)≤t+1 then lag t+1 else lag t

def site (t : Nat) := (↑t:Int)-↑(lag p Y t)
def stream : Column := fun t => Y t (site p Y t)

theorem bounded (t : Nat) :
    hold p Y (lag p Y t)≤t ∧ t<hold p Y (lag p Y t+1) := by
  induction t with
  | zero => rw [lag,initial];exact ⟨Nat.le_refl _,unbounded p Y 1⟩
  | succ t ih =>
    rw [lag]
    split
    next a => have := rises p Y (lag p Y t+1);omega
    omega

theorem increasing {i k : Nat} (h : i<k) : hold p Y i<hold p Y k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have := rises p Y k
    by_cases l : i=k
    · subst i;omega
    have := ih (by omega)
    omega

theorem interval_index {t k : Nat} (a : hold p Y k≤t) (b : t<hold p Y (k+1)) :
    lag p Y t=k := by
  obtain ⟨x,y⟩ := bounded p Y t
  by_cases l : k+1<lag p Y t
  · have := increasing p Y l;omega
  by_cases l : lag p Y t+1<k
  · have := increasing p Y l;omega
  by_cases l : k+1=lag p Y t
  · rw [l] at b;omega
  by_cases l : lag p Y t+1=k
  · rw [l] at y;omega
  omega

theorem motion (t : Nat) : site p Y (t+1)=site p Y t ∨ site p Y (t+1)=site p Y t+1 := by
  rw [site,site,lag];split <;> omega

theorem holds (t : Nat) :
    site p Y (t+1)=site p Y t ↔ ∃k,t+1=hold p Y (k+1) := by
  obtain ⟨a,b⟩ := bounded p Y t
  rw [site,site,lag]
  constructor
  · split
    next l => exact fun _ => ⟨lag p Y t,by omega⟩
    omega
  rintro ⟨k,h⟩
  have r := rises p Y k
  have u := interval_index p Y (k:=k) (t:=t) (by omega) (by omega)
  rw [u,if_pos (by omega)]
  omega

theorem contact (k : Nat) :
    step p (visit p Y k) (stream p Y)=step p (visit p Y k) (ray Y k) := by
  obtain ⟨a,b,c⟩ := between p Y k
  simp only [step,stream,site,ray,interval_index p Y (Nat.le_of_lt a) (Nat.lt_trans b c),
    interval_index p Y (Nat.le_of_lt (Nat.lt_trans a b)) c]

def listen (C : Column) : Nat → Trigger
  | 0 => ⟨0,none⟩
  | k+1 => (step p (listen C k) C).2

theorem replay (k : Nat) : listen p (stream p Y) k=visit p Y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [listen,visit,ih,contact]

theorem online (k : Nat) :
    let C := stream p Y
    let o := hold p Y k
    let s := (visit p Y k).pending
    let (a,b) := appointments p o s
    decideAt p o s (C a) (C b)=
      (result p Y k,hold p Y (k+1),(visit p Y (k+1)).pending) := by
  have h := reads p (visit p Y k) (stream p Y)
  rw [contact] at h
  exact h

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
