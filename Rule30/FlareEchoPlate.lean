import Rule30.FlareEchoCut

/-! An echo cut preserves a common western receiver. The first
intervention is sufficiently far east for a complete clock reset
immediately after the echo. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m k r v : Nat} {w b : Bool}
open Tidepool (input install Pool Opens)
open Center.Reverse renaming word → wrd

structure Slot (t u v k : Nat) (a : Int) : Prop where
  phase : Opens t
  aligned : (u+v+k)%11=0
  timely : u+v+k≤t
  remote : 8+↑v+↑k≤a

def later (x : Row) (u v k : Nat) (a : Int) (w b : Bool) := run (cut x u v a w b) k

theorem nearby (x : Row) (w b : Bool) (e : j+↑k<a-↑v) :
    later x u v k a w b j=run x (u+v+k) j := by
  rw [later,run_add x (u+v) k]
  apply light_cone
  intro p l r
  exact farWest _ _ _ _ _ _ (by omega)

theorem Slot.reset (s : Slot t u v k a) (x : Row) (w b : Bool) :
    Pool (later (input x) u v k a w b) := by
  have g := Tidepool.reset (Tidepool.pool x) (u+v+k) s.aligned
  have l := s.remote
  constructor
  · intro j h
    rw [nearby _ _ _ (by omega),g.1 _ h]
  rw [←g.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases z : j<8
  · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,nearby _ _ _ (by omega)]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d)]

theorem translate {c d : Int} (g : ∀j : Int,d≤j → x (j+c)=y j)
    (n : Nat) (l : d+↑n≤i) : run x n (i+c)=run y n i := by
  induction n generalizing i with
  | zero => rw [run,run,g i (by omega)]
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,
      show i+c-1=i-1+c by omega,show i+c+1=i+1+c by omega,
      ih (by omega),ih (by omega),ih (by omega)]

theorem passSwitch (x : Row) (f : Bool) (h : Opens t) (l : 6-↑t+↑u≤i) :
    switch (Tidepool.install t x) u (a+Pin.shift t 6) f (i+Pin.shift t 6)=
      switch (input x) u a f i := by
  cases f
  · exact Tidepool.preserved x h u i (by omega)
  rw [switch,switch,if_pos rfl,if_pos rfl,Quiet.Beam.veto,Quiet.Beam.veto,
    Tidepool.preserved x h u i (by omega)]
  simp only [show i+Pin.shift t 6=a+Pin.shift t 6 ↔ i=a by omega]

theorem passCut (x : Row) (w b : Bool) (h : Opens t) (l : 6-↑t+↑(u+v)≤i) :
    cut (Tidepool.install t x) u v (a+Pin.shift t 6) w b (i+Pin.shift t 6)=
      cut (input x) u v a w b i := by
  rw [cut,cut]
  by_cases z : i<a+↑v
  · rw [if_pos (by omega),if_pos z]
    exact translate (d:=6-↑t+↑u) (fun j q => passSwitch x _ h q) _ (by omega)
  rw [if_neg (by omega),if_neg z,show a+Pin.shift t 6+↑v=a+↑v+Pin.shift t 6 by omega]
  exact passSwitch x _ h l

def source (x : Row) (u v k : Nat) (a : Int) (w b : Bool) :=
  later (input x) u v k a w b

def panel (x : Row) (t u v k : Nat) (a : Int) (w b : Bool) :=
  later (Tidepool.install t x) u v k (a+Pin.shift t 6) w b

theorem Slot.upper (s : Slot t u v k a) (x : Row) (w b : Bool) (n : Nat)
    (l : 6-↑t+↑(u+v+k+n)≤i) :
    run (panel x t u v k a w b) n (i+Pin.shift t 6)=run (source x u v k a w b) n i := by
  rw [panel,source,later,later,←run_add,←run_add]
  exact translate (d:=6-↑t+↑(u+v)) (fun j q => passCut _ _ _ s.phase q) _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
