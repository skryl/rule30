import Rule30.CompassQueueFlareDriftSwitchAge

/-! After a controlled write on the unmarked orbit, the packet joins the canonical profile. One later change on its predicted line can still remove it. Both changes occur after initialization. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Bell.Crest.Scan.Relay (Contact)
open Center (word_bit)
open Center.Reverse (word short)

open Packet (Has evolve)

variable {m d t n j q k : Nat}

def patch : Nat := 0x3885a9e5a420fa3

theorem initial (q : Nat) : Has (flip bare q) (-28+286*↑q) 58 patch := by
  have table : ∀ i : Fin 58,patch.testBit i.val=
      (if i.val=38 then false else bit (88+↑i.val)) := by decide +kernel
  intro i l
  have a := table ⟨i,l⟩
  dsimp only at a
  rw [a,flip,Copy.flip,line]
  by_cases e : i=38
  · rw [if_pos e,if_pos (by omega),Mill.Socket.orbit,same (j:=88+38) (by omega)]
    decide
  rw [if_neg e,if_neg (by omega),Mill.Socket.orbit]
  exact same (by omega)

set_option maxHeartbeats 1200000 in
theorem joins (q : Nat) : Cut.PulseAt (run (flip bare q) 50) (-17+286*↑q) false := by
  have w := ((launch q).run 24).1
  rw [show center (site (22*q)) (2+24)= -4+286*↑q by unfold center site;omega] at w
  have h : Base (run (flip bare q) 24) (-4+286*↑q) 47 := w.phase (by decide)
  have p := (initial q).after 24 (m:=10) (by decide)
  rw [show -28+286*(q:Int)+↑(24:Nat)= -4+286*↑q by omega] at p
  have g : word (run (flip bare q) 24) (-4+286*↑q) 10=544 := by
    rw [Cut.packedWord p]
    decide +kernel
  have v := Cut.travelFrom (b:=true) h (Or.inr ⟨rfl,g⟩)
  rw [←run_add,show -4+286*(q:Int)-13= -17+286*↑q by omega] at v
  exact v

theorem pulse (h : 0<d) (l : d≤q) :
    mark (run (flip bare q) (572*d-2)) (q-d) := by
  have v := (joins q).flight (22*d-2)
  rw [←run_add,show 50+26*(22*d-2)=572*d-2 by omega,
    show -17+286*(q:Int)-13*↑(22*d-2:Nat)=9+286*↑(q-d:Nat) by omega,
    decide_eq_false (by omega : (22*d-2)%2≠1),Bool.false_xor] at v
  rw [mark,field,Cut.PulseAt,slideWord]
  refine ⟨?_,v.2⟩
  intro i p
  rw [slide,v.1 _ (by omega)]
  congr 1;omega

theorem caught (h : 0<d) (l : d≤q) (j : Nat) :
    mark (watch bare j q (arrive (j+d))) (q-d) := by
  rw [watch,if_neg (by unfold arrive testAt;omega),periodic,
    show arrive (j+d)-testAt j=572*d-2 by unfold arrive testAt;omega]
  exact pulse h l

def restore (j q d t : Nat) := if t<testAt (j+d) then watch bare j q t else
  run (Copy.flip (watch bare j q (testAt (j+d))) (line (q-d))) (t-testAt (j+d))

def quieted (j q d t : Nat) := restore j q d t 2
def check (m j q d t : Nat) := view m (restore j q d (tickAt m t))

theorem rewired (j q : Nat) (u : 0<d) :
    Copy.flip (watch bare j q (testAt (j+d))) (line (q-d))=
    flip (watch bare j q (arrive (j+d))) (q-d) := by
  rw [flip,watch,if_neg (by unfold testAt;omega),watch,
    if_neg (by unfold testAt arrive;omega),←run_add,
    show arrive (j+d)-testAt j+2=testAt (j+d)-testAt j by unfold arrive testAt;omega]

theorem observed (h : 0<d) (l : d≤q) (j : Nat) :
    watch bare j q (testAt (j+d)) (line (q-d))=false := by
  have v := low (caught h l j)
  rw [watch,if_neg (by unfold testAt arrive;omega),←run_add] at v
  rw [watch,if_neg (by unfold testAt;omega),
    show testAt (j+d)-testAt j=arrive (j+d)-testAt j+2 by unfold arrive testAt;omega]
  exact v

theorem restored_trace (h : 0<d) (l : d≤q) (j : Nat) :
    Quiet (quieted j q d) := by
  intro t
  rw [quieted,restore]
  split
  · exact (fired j q).1 _ (by unfold testAt date at *;omega)
  rw [rewired j q h,shield (caught h l j),clock,clock]
  exact same (by unfold testAt at *;omega)

theorem restored_tape (h : 0<d) (l : d≤q) (a : j+d≤t) (m : Nat) :
    check m j q d t=steady m t := by
  have v := restored (j:=j+d) (caught h l j) a m
  rw [check,restore,if_neg (by unfold tickAt testAt;split <;> omega),rewired _ _ h,
    view,blocked v]
  dsimp only
  rw [(obscured v).1,steady]
  have e : even (m+t)=even m ↔ t%2=0 := by
    simp only [even,decide_eq_decide]
    omega
  simp only [e]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch
