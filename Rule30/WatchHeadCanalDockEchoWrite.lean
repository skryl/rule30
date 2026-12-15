import Rule30.WatchHeadCanalDockEchoFamily

/-! The raw write, a comparison with the would-be 00 duration,
and the resulting full launches on the same moving orbit.
The shorter duration is a comparison, never a scheduled command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Compass.Pulse (Word)
open Fast (Clock)

def zeroTime (l : Nat) := 1+2^(3*l)*body [false,false]
def alternative (j : Nat) := zeroTime (2*j+1)+8*costPairs j

theorem advance (j : Nat) :
    onset (2*j+1)=zeroTime (2*j+1)+2^(address j) := by
  rw [onset,zeroTime,show body [false,false]=36 by decide,address,
    show 6*j+4=3*(2*j+1)+1 by omega,Nat.pow_succ 2 (3*(2*j+1))]
  omega

theorem compareTime (j : Nat) :
    onsetAt (2*j+1) j=alternative j+2^(address j) := by
  rw [onsetAt,alternative,advance];omega

variable {x : Clock} {j : Nat}

theorem issue (p : x.Loaded prog) (f : x.E=launch 0 (prior j)) :
    let u := onset (2*j+1)
    x.table 2 (x.row 0)=[true,false] ∧
    x.RawMove (Fast.shape prog) (x.row 0) u ∧
    x.State (CTS.next (source (prior j))) u ∧
    x.parse (x.row u) 3 (zeros (2*j)++[true,false])=true ∧
    x.parse (x.row (zeroTime (2*j+1))) 3 (zeros (2*j)++[false,false])=true := by
  intro u
  have a : x.E+0=launch 0 (true::zeros (2*j)) := f
  have e : u=cost prog 0 true (zeros (2*j)) := by
    rw [cost,Queue.limit,show (zeros (2*j)).length=2*j by simp [zeros],
      show 0+3+3*(2*j)=3*(2*j+1) by omega]
    rfl
  have g := (x.rawMove p a _).mpr e
  have b := ((x.rawTransition p (x.start (w:=prior j) f)).2 _ g).2
  rw [Nat.zero_add] at b
  have r : x.E+u=launch 3 (zeros (2*j)++[true,false]) := by
    rw [e,f]
    exact (Queue.crossed prog 0 true (zeros (2*j))).2
  have z : x.E+zeroTime (2*j+1)=launch 3 (zeros (2*j)++[false,false]) := by
    rw [Queue.added,Queue.limit,show (zeros (2*j)).length=2*j by simp [zeros],
      show 3+3*(2*j)=3*(2*j+1) by omega,zeroTime,f,←Nat.add_assoc,
      Nat.add_right_comm _ 1]
    have q : launch 0 (prior j)+1=launch 3 (zeros (2*j)) := pop 0 true _
    omega
  exact ⟨x.rawRead p 0,g,b,(x.parsed r _ _).mpr ⟨rfl,rfl⟩,(x.parsed z _ _).mpr ⟨rfl,rfl⟩⟩

theorem travel (p : x.Loaded prog) (f : x.E=launch 0 (prior j)) :
    let u := onsetAt (2*j+1) j
    let r := alternative j
    let a := 3*(2*j+1)
    x.parse (x.row u) a [true,false]=true ∧
    x.parse (x.row r) a [false,false]=true ∧
    Rightmost (x.row u) (x.row r) (x.tap (address j)) ∧
    (∀ k, Rightmost (x.row (onset (2*j+1)+k)) (x.row (zeroTime (2*j+1)+k))
      (x.tap (address j))) := by
  intro u r a
  have e : prior j=prior j++[] := (List.append_nil _).symm
  have q := (live p f e).edge f
  have h : x.E+u=launch a [true,false] := by
    rw [Age.edge,Age.current,priorSize] at q
    have b := (history e).1
    unfold source at b
    rw [b,←f] at q
    exact q
  have b : x.E+r=launch a [false,false] := by
    rw [formula,show body [false,false]=36 by decide]
    rw [formula,show body [true,false]=38 by decide] at h
    have l : u=r+2^(address j) := compareTime j
    rw [show address j=a+1 by unfold address a;omega,Nat.pow_succ] at l
    omega
  refine ⟨(x.parsed h _ _).mpr ⟨rfl,rfl⟩,(x.parsed b _ _).mpr ⟨rfl,rfl⟩,?_,?_⟩
  · rw [show u=r+2^(address j) from compareTime j]
    exact x.front _ _
  intro k
  rw [advance,Nat.add_right_comm]
  exact x.front _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
