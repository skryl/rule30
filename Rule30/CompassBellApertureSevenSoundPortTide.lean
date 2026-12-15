import Rule30.CompassBellApertureSevenSoundPortTideWire

/-!
From a raw boot instruction to the very first authenticated report.
The proof identifies both raw appendants, follows the actual stored
bit, and distinguishes the guarded pulse from a same-phase copy.
The aperture still moves between packets and the reader still
uses the raw route.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Pulse (Word)

variable {p : Plan.Target} {w : Word} {i : Nat} {c : Clock}

def written (p : Plan.Target) (i : Nat) := offset p i+48
def ahead (v : Word) := (rest true++serial v)++[false]

structure Delivery (p : Plan.Target) (w : Word) (i : Nat) (c : Clock) (v : Word) : Prop where
  boot : fetch c (rules p w) (age p w (writer p)) (writer p)=serial w
  issued : fetch c (rules p w) (age p w (offset p i+47)) (offset p i+47)=flag
  stored : tape p w (written p i)=ahead v++true::crest.tail
  reach : written p i+(ahead v).length=command (receipt p i v)
  first : FirstAt c (rules p w) (receipt p i v) (age p w (command (receipt p i v)))
  fired :
    let j := receipt p i v
    let n := age p w (command j)
    High (run c.x (c.P*n)) (spot c j n)
  veto :
    let j := receipt p i v
    let n := age p w (command j)
    let r := c.P*age p w (written p i)
    ¬Pulse (run (Chorus.edited c (5*j) r) (c.P*n-r)) (spot c j n)

theorem journey (h : First p w i) (g : Installed p w c)
    (l : ∀m,Local c m) : ∃v,Delivery p w i c v := by
  obtain ⟨j,v,o,b,_,a,d⟩ := generated p w h
  obtain ⟨f,y⟩ := firstReceipt p w h d
  let k := receipt p i v
  have s : written p i+(ahead v).length=command k := by
    rw [ahead,List.length_append,List.length_append,length,show (rest true).length=12 from rfl,
      show [false].length=1 from rfl]
    unfold written offset command k receipt;omega
  obtain ⟨u,t⟩ := signal p w k f
  have z : tape p w (command k)≠[] := by rw [t];exact List.cons_ne_nil _ _
  have e := g.ageAt z
  rw [t] at e
  have r : High (run c.x (c.P*age p w (command k))) (spot c k (age p w (command k))) :=
    l k _ true u e
  refine ⟨v,(loaded g).2.1,?_,?_,s,firstAt g (fun m _=>l m) f y,r,?_⟩
  · have m : tape p w (offset p i+47)=true::(rest true++serial v) := by
      rw [tape,Siren.add,b,ordinary]
      rfl
    have u : tape p w (offset p i+47+1)=(rest true++serial v)++flag := by
      rw [List.append_assoc];exact a
    exact (sendsAt g m u).2.1
  · rw [written,a,ahead,List.append_assoc,List.append_assoc,List.singleton_append]
    rfl
  · have b' : written p i<command k := by unfold written offset command k receipt;omega
    exact cutOff (Nat.mul_le_mul_left c.P (Nat.le_of_lt (g.earlier b' z))) r

theorem trip (h : First p w i) : ∃v,Delivery p w i (board p w) v :=
  journey h (ready p w) (fun _=>unlimited _ _ _)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
