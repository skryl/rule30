import Rule30.FlareEchoFilm

/-! A source may repeat in its moving frame. Prepend an arbitrary
number of complete source periods before a known physical receiver
state. Time reversal is used for initialization only. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo.Delay
open DoubleRelay.Bobbin.Track
open Quick.Seven.Library.Steer.Back (repair restore)
open Pin.Passage (Verdict)
set_option Elab.async false
variable {x y : Row} {r a i j h : Int} {t u n m k v d : Nat} {w b : Bool}

/-- Displace the later receiver far enough to keep the entire old
observation period quiet. The correction aligns the Flare phase. -/
def spread (d : Nat) : Int := 32*↑d+(-71*↑d)%143

def offset (d : Nat) := spread d-↑d

def Repeats (x : Row) (r : Int) (d : Nat) :=
  ∀j≥r,run x d (j+↑d)=x j

def install (x : Row) (r : Int) (d : Nat) :=
  repair (Beam.east x (offset d)) d (r+spread d-1) (Beam.east x (spread d))

theorem Repeats.matches (p : Repeats x r d) :
    ∀j>r+spread d-1,Beam.east x (spread d) j=run (Beam.east x (offset d)) d j := by
  intro j l
  rw [Beam.east,Beam.translate,show j-offset d=j-spread d+↑d by unfold offset;omega,
    p _ (by omega)]

theorem Repeats.prepared (p : Repeats x r d) :
    run (install x r d) d=Beam.east x (spread d) :=
  (restore p.matches).1

theorem Repeats.initial (p : Repeats x r d) (l : r≤i) :
    install x r d (i+offset d)=x i := by
  have g := (restore p.matches).2 0 (Nat.zero_le _) (i+offset d) (by unfold offset;omega)
  rw [run,run,Beam.east,Int.add_sub_cancel] at g
  exact g

theorem Repeats.kept (p : Repeats x r d) (t : Nat) (i : Int) (l : r+↑t≤i) :
    run (install x r d) t (i+offset d)=run x t i :=
  Echo.translate (d:=r) (fun _ e => p.initial e) t l

theorem Repeats.future (p : Repeats x r d) (t : Nat) (i : Int) :
    run (install x r d) (d+t) i=run x t (i-spread d) := by
  rw [run_add,p.prepared,Beam.translate]

theorem fits (f : Pin.Fits t a) (d : Nat) : Pin.Fits (d+t) (a+spread d) := by
  unfold Pin.Fits spread at *
  omega

theorem shiftPort (g : Pin.Port (run x t) a)
    (e : ∀j,run y n j=run x t (j-h)) : Pin.Port (run y n) (a+h) := by
  constructor
  · intro j l
    rw [e,g.1 _ (by omega),show 83+(j-h-(a-9))=83+(j-(a+h-9)) by omega]
  rw [←g.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<9
  · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,e]
    congr 1
    omega
  have k := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) k),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) k)]

theorem Repeats.port (p : Repeats x r d) (g : Pin.Port (run x t) a) :
    Pin.Port (run (install x r d) (d+t)) (a+spread d) :=
  shiftPort g (p.future t)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo.Delay
