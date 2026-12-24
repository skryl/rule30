import Rule30.BobbinRelayRailTwentyThreeStrikeSerial

/-! One periodic path, with no jumps between tiles. Track the chosen ray for two ticks, go west 144 times, then wait until the next sample. From every start the readout returns to the nominal input after a finite prefix. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def leg (m : Nat) : Int :=
  if m≤2 then ↑m else if m≤146 then 4-↑m else -142

def path (t m : Nat) := (↑t:Int)-5-142*↑(m/230 : Nat)+leg (m%230)

def viewAt (a : Data) (t m : Nat) := run (active 0 a) (t+m) (path t m)

variable {a b : Data} {t i n v : Nat}

theorem pace (t m : Nat) : path t m-1≤path t (m+1) ∧ path t (m+1)≤path t m+1 := by
  unfold path leg
  split <;> split <;> first |omega|split <;> try omega
  all_goals split <;> omega

theorem stride (t m : Nat) : path t (m+230)=path t m-142 := by
  rw [path,path,show (m+230)%230=m%230 by omega]
  omega

theorem actual (a : Data) (t i : Nat) (l : v≤2) :
    viewAt a t (230*i+v)=seeing a (t+v) i := by
  rw [viewAt,seeing,path,show (230*i+v)%230=v by omega,leg,if_pos l,
    show t+(230*i+v)=t+v+230*i by omega]
  congr 1
  omega

theorem calm (a : Data) (l : v≤2) (e : t+2≤19*i) :
    viewAt a t (230*i+v)=(a i ^^ pattern (t+v)) := by
  rw [actual _ _ _ l,eventuallyFresh _ (by omega)]

theorem serialPrefix (t n : Nat) (a b : Data) :
    (∀i<n,viewAt a t (230*i)=viewAt b t (230*i)) ↔ (∀i<n,a i=b i) := by
  have g (a : Data) (i : Nat) : viewAt a t (230*i)=pins 0 (t+230*i) a i :=
    (actual a t i (v:=0) (by omega)).trans (sampleAt _ _ _)
  constructor
  · intro h i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro l
      have p := difference (a:=a) (b:=b) (i:=i) 0 (t+230*i) (fun j u => ih j u (by omega))
      rw [←g,←g,h i l] at p
      exact (show ∀u v w : Bool,(u ^^ u)=(v ^^ w) → v=w by decide) _ _ _ p
  intro h i l
  rw [g,g,preserve _ _ h i l]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
