import Rule30.DoubleRelayBobbinTrackPostBugleRead
import Rule30.DoubleRelayBobbinTrackPostBuglePeriod

/-! A single literal word or its sparse version, checked at all
candidate starts from tick zero. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (Blank Frame found)

def fire (p : Plan) (v : Bool) (n : Nat) :=
  time p n+point (p n) (state p v n)

variable {x : Row} {p : Plan} {v : Bool} {n t : Nat}

theorem cover (p : Plan) (t : Nat) :
    ∃n,time p n≤t ∧ t<time p (n+1) := by
  induction t with
  | zero =>
    have := increasing p 0
    exact ⟨0,Nat.le_refl _,by omega⟩
  | succ t ih =>
    obtain ⟨n,a,b⟩ := ih
    by_cases u : t+1<time p (n+1)
    · exact ⟨n,by omega,u⟩
    have := increasing p (n+1)
    exact ⟨n+1,by omega,by omega⟩

theorem inside (d : Order) (v : Bool) : point d v+51200<duration d := by
  cases v <;> simp [point,duration] <;> omega

theorem detect (g : gate x (tape p 0) v) (dense : Bool) (t : Nat) :
    found true dense x t ↔ ∃n,admits (p n) (state p v n)=true ∧ t=fire p v n := by
  constructor
  · intro h
    obtain ⟨n,l,u⟩ := cover p t
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [time] at u
    obtain ⟨s,e⟩ := (within g n dense (t:=r) (by omega)).mp h
    exact ⟨n,s,by rw [e];rfl⟩
  rintro ⟨n,h,rfl⟩
  exact (within g n dense (by have := inside (p n) (state p v n);omega)).mpr ⟨h,rfl⟩

theorem sensor (p : Plan) (v : Bool) (dense : Bool) (t : Nat) :
    found true dense (init p v) t ↔
      ∃n,admits (p n) (run (init p v) (time p n) 164)=true ∧
        t=time p n+point (p n) (run (init p v) (time p n) 164) := by
  simp only [actual,detect (first p v),fire]

theorem literal (p : Plan) (v : Bool) (t : Nat) :
    (∀j,j<5242 → run (init p v) (t+j) (-884)=Beacon.word j) ↔
      ∃n,admits (p n) (state p v n)=true ∧ t=fire p v n :=
  (Beacon.denseTest true _ t).symm.trans (detect (first p v) true t)

theorem window (g : gate x (tape p 0) v) (dense : Bool) (n : Nat)
    (a : time p n≤t) (b : t<time p (n+1)) :
    found true dense x t ↔ admits (p n) (state p v n)=true ∧ t=fire p v n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [time] at b
  rw [within g n dense (by omega),fire,Nat.add_left_cancel_iff]

theorem strict (p : Plan) (v : Bool) (n : Nat) : fire p v n<fire p v (n+1) := by
  unfold fire
  rw [time]
  have := inside (p n) (state p v n)
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
