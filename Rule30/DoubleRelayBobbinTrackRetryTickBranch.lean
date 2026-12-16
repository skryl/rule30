import Rule30.DoubleRelayBobbinTrackRetryTickFlight

/-! A received bit chooses a different point on the same ray.
The successor date carries its value. The receiver still finds the
target and reverses the low versus empty verdict at the new contact. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def shifted (d : Nat) (x y : Contact) := y.date=x.date+d ∧ y.site=x.site+↑d

variable (p : CTS.Program) (w : Word) (n : Nat) (c : Channel)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => Rail.record p X
local notation "A" => Rail.Double.reg p Rail.Double.simple F n
local notation "B" => Rail.Double.time p Rail.Double.simple n A c
local notation "I" => index (3*n) c
local notation "K" => Queue.Diagonal.date p I
local notation "S" => round p (run X) K
local notation "Y" => Wall.changed p w n c

theorem steer (h : w.length≤n) (v : c=.head ∨ c=.late) :
    let a := point p (run X) (2*K+1)
    let b := point p Y (2*K+1)
    point p Y (2*K)=point p (run X) (2*K) ∧
      (shifted (2^(S).m) a b ∨ shifted (2^(S).m) b a) := by
  have z : round p Y K=S := unchanged p w n c (Nat.le_refl _)
  obtain ⟨r,l⟩ := pair p (run X) K
  obtain ⟨g,u⟩ := pair p Y K
  rw [z] at g u
  dsimp only
  rw [g,r,u,l]
  refine ⟨rfl,?_⟩
  simp only [shifted,second,changed_bit p w n c h v]
  cases b : x p (run X) K S
  · left
    rw [Bool.not_false,choice]
    exact ⟨rfl,by omega⟩
  right
  rw [Bool.not_true,choice]
  exact ⟨rfl,by omega⟩

theorem switched (h : w.length≤n) (v : c=.head ∨ c=.late) :
    (action p Y (2*K+1)).report=
      (Rail.Seek.take p (Rail.Seek.memory p F K) (some (!F B))).1 := by
  have z : round p Y K=S := unchanged p w n c (Nat.le_refl _)
  have a : K=Queue.Diagonal.date p (S).u.rank := by rw [(target p w n c v).2.2]
  have ne : x p (run X) K S≠y p (run X) K S :=
    opposite w (valid p (run X) K) a _
  rw [raw p w n c v] at ne
  rw [second_action p Y K (pair p Y K).2,z]
  simp only [output,Rail.Seek.Hold.accept,changed_bit p w n c h v,changed_pair p w n c h v,
    if_neg (fun e => ne (Bool.not_inj e)),raw p w n c v,projected]

local notation "L" => Queue.Diagonal.date p (3*n+2)
local notation "V" => Wall.changed p w n Channel.late
local notation "M" => Rail.Double.measure p Rail.Double.simple F n A

theorem low (h : w.length<n) :
    (action p V (2*L+1)).report=some (Sparse.swap (tape p w n).head?) := by
  have s := switched p w n .late (Nat.le_of_lt h) (Or.inr rfl)
  simp only [index,(Rail.Seek.stage p w n).2.2] at s
  rw [s]
  change some (Rail.Seek.finish p (Sparse.Single.record p 0 w n) ((M).1,!(M).2)).1=_
  have e := Rail.Double.generated_pair w (Rail.Double.available p) (Nat.le_of_lt h)
  dsimp only at e
  rw [←e]
  simp only [Rail.Seek.finish,(Rail.Seek.unpack p w n).1,(Rail.Seek.unpack p w n).2,
    Rail.Double.after_input w (Rail.Double.available p) h,Rail.Double.step,Rail.Double.finish]
  generalize Rail.Double.measure p Rail.Double.simple F n _=v
  cases v with
  | mk x y => cases x <;> cases y <;> rfl

theorem toggle (h : w.length<n) (u : (tape p w n).head?≠some true) :
    report p V (point p V (2*L+1)).date ↔
      ¬report p (run X) (point p (run X) (2*L+1)).date := by
  have z : (action p (run X) (2*L+1)).report=some (tape p w n).head? :=
    (delivered p w _ _).mpr ⟨n,rfl,rfl⟩
  rw [at_contact,at_contact,low p w n h,z]
  cases e : (tape p w n).head? with
  | none => decide
  | some b =>
    cases b
    · decide
    contradiction

end Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
