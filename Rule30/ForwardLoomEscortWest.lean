import Rule30.ForwardLoomEscortShield

/-! The comparison row has a period-143 west on every input. On a
negative outcome the late pulse reaches the permanent shield too late. -/
namespace Rule30.ForwardLoom.Escort
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile Weave
open HiddenTile.Restart (under)
open Scale (wire stop pin detector)

theorem under_wall (c : Nat → Nat) (t : Nat) :
    Base (under c 0 t target) (-9-32*↑t) (18-71*↑t) := by
  induction t generalizing c with
  | zero =>
    intro i hi
    rw [under,Restart.rewind,show 0-↑((0:Int)-↑(0:Nat)-i-1).toNat-1=i by omega,
      target,if_pos (by omega)]
    congr 1
  | succ t ih =>
    rw [show (-9:Int)-32*↑(t+1)= -9-32*↑t-32 by omega,
      show (18:Int)-71*↑(t+1)=18-71*↑t-71 by omega]
    apply Back.prior
    intro i hi
    rw [Siren.one _ _ _ _ _ (by omega)]
    exact ih (Siren.later c) i hi

def clockPair (w : Script) (k t : Nat) := pair (17+offset (wire w k)+t)

def board (x : Row) (w : Script) (k : Nat) : Row := fun i =>
  if i< -↑(stop w k) then under (clockPair w k) 0 (stop w k) target i
  else place x (Scale.start w) (wire w k) i

def Setup (x : Row) (w : Script) (k : Nat) :=
  Loaded x (Scale.start w) (wire w k) ∧
    ∀ i : Int, i< -↑(stop w k) → x i=under (clockPair w k) 0 (stop w k) target i

theorem ready (x : Row) (w : Script) (k : Nat) : Setup (board x w k) w k := by
  have g := Scale.geometry w k
  have h := loaded x (Scale.start w) (wire w k)
  constructor
  · constructor
    · apply Scale.congruent h.1
      intro i l _
      rw [board,if_neg (by omega)]
    intro i hi
    rw [board,if_neg (by omega)]
    exact h.2 i hi
  intro i hi
  rw [board,if_pos hi]

theorem above (x : Row) (w : Script) (k : Nat) {i : Int} (e : pin w≤i) :
    board x w k i=x i := by
  have := Scale.origin w
  unfold pin at e
  rw [board,if_neg (by omega),upper _ _ _ e]

theorem below (x y : Row) (w : Script) (k : Nat) {i : Int} (e : i<pin w) :
    board x w k i=board y w k i := by
  unfold board
  rw [Weave.separate x y _ _ e]

theorem west (x : Row) (w : Script) (k : Nat) :
    Base (board x w k) (-9-32*↑(stop w k)) (18-71*↑(stop w k)) := by
  intro i hi
  rw [board,if_pos (by omega),under_wall _ _ _ hi]

variable {x : Row} {w : Script} {k : Nat} {s : Bool}

theorem Setup.silent (h : Setup x w k) (e : x (pin w)=s) (l : k≤score w s) :
    ¬detector.eventually x := by
  have a := Scale.geometry w k
  have u := Scale.origin w
  have g := Scale.bound _ _ _ l
  rintro ⟨t,f⟩
  by_cases n : stop w k≤t+23
  · apply Closed.quiet _ n f
    have b : Closed (run x (0+stop w k)) := by
      apply Restart.realized (c:=clockPair w k)
      · intro i hi
        exact h.2 i (by omega)
      intro r hr
      rw [show (0:Int)-↑(stop w k)-↑(0:Nat)=Scale.start w-↑(width (wire w k)) by omega,
        Nat.zero_add]
      exact h.1.idle e (by omega)
    rwa [Nat.zero_add] at b
  have z : Strip (Ruler.frame x t) (-↑t-64) 65 Scale.mark := by
    rw [show -↑t-64= -64-↑t by omega]
    exact (Scale.fires x t).mp f
  exact Scale.approach_pin h.1 e (q:=-↑t) (t:=t) (by omega) (by omega) (by omega) (Scale.last z)

theorem result (x : Row) (w : Script) (k : Nat) :
    detector.eventually (board x w k) ↔ score w (x (pin w))<k := by
  have e := above x w k (Int.le_refl _)
  exact ⟨fun h => Nat.lt_of_not_ge fun a => (ready x w k).silent e a h,
    fun h => ⟨_,Scale.positive (ready x w k).1 e h⟩⟩

end Rule30.ForwardLoom.Escort
