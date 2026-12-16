import Rule30.DoubleRelayBobbinTrackPostBugleDetector

/-! Run the receiver without interruption across a one-site edit.
Candidates starting before the edit are unchanged, even if the
recording they use ends after the edit. -/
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
open Beacon (Blank found needed word)

def edited (x : Row) (N t : Nat) :=
  if t<N then run x t (-884)
  else run (change (run x N)) (t-N) (-884)

def Seen (dense : Bool) (c : Nat → Bool) (t : Nat) :=
  ∀j,j<5242 → needed true dense j → c (t+j)=Beacon.word j

variable {x : Row} {p : Plan} {v : Bool} {n N t : Nat}

theorem far (x : Row) (h : t<N+1048) : edited x N t=run x t (-884) := by
  rw [edited]
  split
  · rfl
  rename_i l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show N≤t by omega)
  rw [run_add,Nat.add_sub_cancel_left]
  apply light_cone
  intro i _ u
  rw [change,Quiet.Beam.veto,if_neg (by omega),run]

theorem crossed (g : Blank (run (run x N) 482)) (dense : Bool) (h : t<N) :
    Seen dense (edited x N) t ↔ found true dense x t := by
  by_cases w : t+5241<N+1048
  · constructor
    · intro a j u r
      change j<5242 at u
      exact (far x (t:=t+j) (N:=N) (by omega)).symm.trans (a j u r)
    intro a j u r
    exact (far x (t:=t+j) (N:=N) (by omega)).trans (a j u r)
  have z (j : Nat) (l : 22≤j) (r : j≤422) :
      run x (N+482+j) Apex.sensor=false := by
    rw [run_add,run_add]
    exact g j l r
  constructor
  · intro a
    obtain ⟨j,b,c,d⟩ := Beacon.cover true (N+482-t) (by omega) (by change _≤5218;omega)
    have u := Beacon.high true j b
    have q := (a j u.1 (Or.inr (Or.inr b))).trans u.2
    rw [far x (by omega),show t+j=N+482+(t+j-(N+482)) by omega] at q
    have e := z (t+j-(N+482)) (by omega) (by omega)
    exact False.elim (Bool.noConfusion (q.symm.trans e))
  exact fun a => False.elim (Beacon.gap a (s:=N+482) (by omega) (by change _≤t+5218;omega) z)

theorem onward (x : Row) (dense : Bool) (l : N≤t) :
    Seen dense (edited x N) t ↔ found true dense (change (run x N)) (t-N) := by
  unfold Seen found
  have h (j : Nat) : edited x N (t+j)=run (change (run x N)) (t-N+j) (-884) := by
    rw [edited,if_neg (by omega),show t+j-N=t-N+j by omega]
  simp only [h]
  rfl

theorem kept (g : gate x (tape p 0) v) (n : Nat) (dense : Bool) (l : t<time p n) :
    Seen dense (edited x (time p n)) t ↔ found true dense x t :=
  crossed (blank (send (execute g n))) _ l

theorem changed (p : Plan) (v : Bool) (n : Nat) (dense : Bool) (h : time p n≤t) :
    Seen dense (edited (init p v) (time p n)) t ↔
      ∃m,admits (rest p n m) (state (rest p n) (!(state p v n)) m)=true ∧
        t-time p n=fire (rest p n) (!(state p v n)) m := by
  rw [onward _ _ h]
  exact detect (toggle (input p v n)) dense _

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
