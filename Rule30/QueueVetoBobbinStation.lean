import Rule30.QueueVetoBobbinTime

/-! The final observer checks the same two adjacent sites at
every tick on every input. Its answer is the generated bit. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192

def links (n k : Nat) := trigger n k+1
def shift (n k : Nat) := station n k-41*↑(links n k)
def mount (w : Word) (k : Nat) := Copper.place (line w k) (shift w.length k)
def cells (n k : Nat) := (↑socket.width+crown n-shift n k+327).toNat

def encode (k : Nat) := Window.patch (fun w => mount w k) (fun n => cells n k)

def row (w : Word) (k : Nat) := (encode k).row w

variable (w : Word) (k : Nat)

theorem left : Lower (mount w k) (-328) 0 := by
  have g := (Coupler.downstream (Copper.rewound (response w k).1.1) 9).phase
    (u:=0) (by decide)
  intro i
  rw [mount,Copper.place,show shift w.length k+(-328-↑i)=
    station w.length k-41*↑(trigger w.length k)-41*↑(9:Nat)-↑i by unfold shift links;omega,g]

theorem right (i : Int) (l : -327+↑(cells w.length k)≤i) : mount w k i=false := by
  unfold cells at l
  rw [mount,Copper.place,header _ _ _ (by omega),top,socket.north _ (by omega)]

private theorem flat (f : Word → Row) (len : Nat → Nat)
    (a : Lower (f w) (-328) 0) (b : ∀i : Int,-327+↑(len w.length)≤i → f w i=false) :
    (Window.patch f len).row w=f w := by
  funext i
  rw [Encoding.row]
  dsimp only [Window.patch]
  by_cases h : i< -327
  · rw [if_pos h,wall_read]
    have e := a (-327-i-1).toNat
    rw [show -328-↑(-327-i-1).toNat=i by omega] at e
    exact e.symm
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show -327+↑(i- -327).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn] at g
  rw [b i (by omega)]
  simp [Period.read]

theorem encoded : row w k=mount w k :=
  flat w (fun v => mount v k) (fun n => cells n k) (left w k) (right w k)

def point (t : Nat) (i : Int) := i+↑t-shift w.length k

theorem physical (t : Nat) (i : Int) :
    run (row w k) t (point w k t i)=frame (line w k) t i := by
  rw [encoded,mount,Copper.translate,point,show shift w.length k+
    (i+↑t-shift w.length k)=i+↑t by omega]
  rfl

theorem moving (j : Nat) (i : Int) :
    run (row w k) (commandAt w j) (point w k (commandAt w j) i)=
      (clock w k).row (stamp w j) i := by rw [physical,projection]

open CopperGuard.Two (hitAt)
open Repetition (Failed)
open Watched (alarm)

def due (n k : Nat) := trigger n k+(72+129*links n k)

variable (w : Word) (k : Nat)

theorem report (q : parity w=false) : Watched.Control.First (row w k) (due w.length k) := by
  obtain ⟨g,e⟩ := response w k
  have h := (Copper.announce g
    (Copper.clean g.1 (Nat.lt_succ_self _)) (e.trans q)).1
  rw [encoded]
  exact ⟨(hitAt ..).mpr h.1,fun t l a => h.2 t l ((hitAt ..).mp a)⟩

theorem never (q : parity w=true) (t : Nat) : ¬alarm.fires (run (row w k) t) := by
  rw [encoded,mount,hitAt]
  obtain ⟨g,e⟩ := response w k
  by_cases l : t<trigger w.length k
  · obtain ⟨_,_,_,p⟩ := Copper.clean g.1 (n:=links w.length k) (Nat.lt_succ_self _)
    exact p t l
  rw [show t=trigger w.length k+(t-trigger w.length k) by omega,run_add]
  exact (g.block (e.trans q)).1 _ _

theorem decision :
    alarm.eventually (row w k) ↔ parity w=false := by
  cases q : parity w
  · exact iff_of_true ⟨_,(report w k q).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => never w k q t h) (by decide)

theorem heartbeat :
    Failed (run (row w k)) 0 ↔ parity w=false := by
  obtain ⟨g,e⟩ := response w k
  rw [encoded,mount,Copper.centered,shift,
    Copper.inTime g (Copper.clean g.1 (n:=links w.length k) (Nat.lt_succ_self _)),e]

theorem noPremature (t : Nat) (l : t<due w.length k) :
    ¬alarm.fires (run (row w k) t) := by
  cases q : parity w
  · exact (report w k q).2 t l
  exact never w k q t

end Rule30.QueueVeto.Bobbin
