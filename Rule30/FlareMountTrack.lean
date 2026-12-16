import Rule30.FlareMountTime

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

open Prefix (alarm)

def view (x : Row) (t : Nat) : Row := fun i => x (i+↑t)

/-- The moving parse is on the actual row in the relation.
No extra orbit is advanced by the detector. -/
structure Track {p : Program} (q : Program) (w : Word) (j : Nat)
    (s : Config p) (x : Row) : Prop where
  reached : visit p w j
  source : s=tapeAt p w j
  physical : x=run ((code p q).row w) (time p w j)
  parsed : Binary.parse (clock p q w) (raw p).length (view x (time p w j)) j s.tape=true

variable {p q : Program} {w : Word} {j : Nat} {s : Config p} {x : Row}

theorem track (q : Program) (h : visit p w j) :
    Track q w j (tapeAt p w j) (run ((code p q).row w) (time p w j)) :=
  ⟨h,rfl,rfl,(atCommand q h).2.1⟩

theorem Track.only (a : Track q w j s x) (k : Nat) (v : Word) :
    Binary.parse (clock p q w) (raw p).length (view x (time p w j)) k v=true ↔
      j=k ∧ v=s.tape := by
  rw [a.physical,a.source]
  change Binary.parse (clock p q w) _ (moving p q w j) k v=true ↔ _
  rw [film]
  obtain ⟨_,r,l⟩ := Binary.reaches (c:=clock p q w) rfl a.reached
  exact Binary.parsed _ r l k v

theorem Track.finish (a : Track q w j s x) (g : Sound p q) (c : Complete p q)
    (b : halted s) : alarm.eventually x := by
  rw [a.source] at b
  have z := c w ⟨j,b⟩
  have e : time p w j≤date p q w := by
    have := precedence g a.reached z
    unfold date Mill.event;omega
  refine ⟨date p q w-time p w j,?_⟩
  rw [a.physical,encoded,←run_add,Nat.add_sub_of_le e]
  exact (lamp p z).1

theorem Track.advance (a : Track q w j s x) (g : Sound p q) (b : ¬halted s) :
    ∃ d,0<d ∧
      (∀ k,Binary.Move (clock p q w) (shape p) (view x (time p w j)) k ↔ k=d) ∧
      Track q w (j+1) (next s) (run x (period p*d)) ∧
      ∀ i<period p*d, ¬alarm.fires (run x i) := by
  rw [a.source] at b
  have h := completeVisit a.reached b
  obtain ⟨d,u,r,e,_⟩ := stepAt q h
  rw [a.physical,a.source]
  refine ⟨d,u,r,?_,?_⟩
  · rw [←run_add,e,show next (tapeAt p w j)=tapeAt p w (j+1) from
        (Focus.Path.successor ..).symm]
    exact track q h
  intro i l
  rw [←run_add,encoded]
  cases z : persistent q w
  · have := precedence g h z
    exact (lamp p z).2 _ (by unfold date Mill.event;omega)
  exact fun f => (hush p z).2 ⟨_,(Prefix.fires _).mp f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
