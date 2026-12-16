import Rule30.DoubleRelayBobbinTrackQuietSpareFlight

/-! Editing either generated site during flight. The two diagnostic
writes can be separated by any number of two-tick intervals. On the
positive branch the end detector keeps its original first-hit time. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
set_option Elab.async false

def write (x : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else x i

variable {x : Row} {m : Nat} {b c : Bool}

theorem Flight.reach (h : Flight x m b c) (i : Nat) (l : i<m) :
    Flight (run x (2*i)) (m-i) b c := by
  induction i with
  | zero => simpa [run]
  | succ i ih =>
    have d := ih (by omega)
    rw [show m-i=m-(i+1)+1 by omega] at d
    rw [Nat.mul_succ,run_add]
    exact d.step (by omega)

theorem Flight.leftWrite (h : Flight x m b c) (p : 0<m) (v : Bool) :
    Flight (write x (L m) v) m v c := by
  refine ⟨fun i l => ?_,by simp [write],?_,?_,?_⟩
  · rw [write,if_neg (by omega),h.left _ l]
  · intro i l u
    rw [write,if_neg (by omega),h.gap i l u]
  · rw [write,if_neg (by unfold L R;omega),h.mark]
  intro f i l u
  rw [write,if_neg (by unfold L R at *;omega),h.clear f _ l u]

theorem Flight.rightWrite (h : Flight x m b false) (p : 0<m) (v : Bool) :
    Flight (write x (R m) v) m b v := by
  refine ⟨fun i l => ?_,?_,?_,by simp [write],?_⟩
  · rw [write,if_neg (by unfold L R at *;omega),h.left _ l]
  · rw [write,if_neg (by unfold L R;omega),h.data]
  · intro i l u
    rw [write,if_neg (by omega),h.gap i l u]
  intro f i l u
  rw [write,if_neg (by omega),h.clear rfl _ l u]

def test (y : Nat → Row) (s : Nat) := y s 0=true ∧ y (s+1) 0=false
def alarm (y : Nat → Row) := ∃s,test y s
def splice (x : Row) (i : Nat) (y : Nat → Row) (s : Nat) : Row :=
  if s<2*i then run x s else y (s-2*i)

theorem Flight.splice_iff (h : Flight x m b c) (i : Nat) (l : i<m) (y : Nat → Row) :
    alarm (splice x i y) ↔ alarm y := by
  constructor
  · rintro ⟨s,u,v⟩
    by_cases g : s<2*i
    · rw [splice,if_pos g,h.ground _ (by omega)] at u
      contradiction
    rw [splice,if_neg g] at u
    rw [splice,if_neg (by omega),show s+1-2*i=s-2*i+1 by omega] at v
    exact ⟨_,u,v⟩
  rintro ⟨s,u,v⟩
  refine ⟨2*i+s,?_⟩
  simp only [Race.test,splice,show ¬2*i+s<2*i by omega,show ¬2*i+s+1<2*i by omega,
    if_false,Nat.add_sub_cancel_left,show 2*i+s+1-2*i=s+1 by omega,u,v,and_self]

def adjust (x : Row) (m i : Nat) (d : Bool) :=
  splice x i (run (write (run x (2*i)) (L (m-i)) d))

theorem active_edit (h : Flight x m b true) (i : Nat) (l : i<m) (d : Bool) :
    alarm (adjust x m i d) ↔ d=true := by
  rw [adjust,h.splice_iff _ l]
  have e := ((h.reach i l).leftWrite (by omega) d).test (by omega)
  rw [Bool.and_true] at e
  exact e

def experiment (x : Row) (m i j : Nat) (v w : Bool) :=
  let y := write (run x (2*i)) (L (m-i)) v
  let z := write (run y (2*j)) (R (m-i-j)) w
  splice x i (splice y j (run z))

theorem separated (h : Flight x m b false) (i j : Nat) (l : i+j<m) (v w : Bool) :
    alarm (experiment x m i j v w) ↔ (v && w)=true := by
  let y := write (run x (2*i)) (L (m-i)) v
  have g : Flight y (m-i) v false := (h.reach i (by omega)).leftWrite (by omega) v
  have u := (g.reach j (by omega)).rightWrite (by omega) w
  unfold experiment
  change alarm (splice x i (splice y j _)) ↔ _
  rw [h.splice_iff _ (by omega),g.splice_iff _ (by omega)]
  exact u.test (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
