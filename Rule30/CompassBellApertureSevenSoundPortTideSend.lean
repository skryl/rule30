import Rule30.CompassBellApertureSevenSoundPortTideGhost

/-! The input is an actual appendant in the top program strip.
Equal-length inputs share the same shape, initial tape and age.
The data themselves come from the ordinary sites of the row.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock shape raw fetchRaw)
open Queue.Flare.Focus
open Pulse (Word)

def strip (c : Clock) (s : List Nat) (n : Nat) :=
  let t := c.P*n+(c.P-1)
  List.ofFn fun i : Fin s.sum=>run c.x t (c.d+1+↑i.val+↑t)

def fetch (c : Clock) (s : List Nat) (n j : Nat) :=
  fetchRaw s (strip c s n) (3*j)

theorem physical (c : Clock) (s : List Nat) (n : Nat) :
    strip c s n=c.table s.sum (c.row n) := by
  unfold strip Clock.table Clock.row
  dsimp only
  rw [←Ruler.add]
  rfl

variable {c : Clock} {p : Plan.Target} {w v u : Word} {j n : Nat}

theorem read (g : Installed p w c) (n j : Nat) :
    fetch c (rules p w) n j=(source p w).prog.rules (Queue.phase (source p w).prog (3*j)) := by
  rw [fetch,physical,rules,c.rawRead g.loaded,Queue.Fast.fetched]

theorem sendsAt (g : Installed p w c) (h : tape p w j=true::u) (a : tape p w (j+1)=u++v) :
    Chorus.Ticket c (rules p w) j (age p w j) ∧
      fetch c (rules p w) (age p w j) j=v ∧
      c.E+age p w (j+1)=Queue.launch (3*j+3) (u++v) ∧
      (∀d,c.RawMove (rules p w) (c.row (age p w j)) d ↔ age p w j+d=age p w (j+1)) := by
  have t : tape p w j≠[] := by rw [h];simp
  have f := live t
  have z := (Path.reaches (p:=(source p w).prog) (w:=key p) (k:=j)
    (fun i l=>f _ (by omega))).1
  obtain ⟨_,_,d,_,s,y,_⟩ := Path.move g.loaded g.starts f
  refine ⟨g.atTime t,?_,?_,?_⟩
  · rw [read g,←z]
    change (Path.state (source p w).prog (key p) j).tape=true::u at h
    change (Path.state (source p w).prog (key p) (j+1)).tape=u++v at a
    rw [Path.successor,CTS.next,h] at a
    exact List.append_cancel_left a
  · have b := (Path.reaches f).2
    rw [←g.starts,show 3*(j+1)=3*j+3 by omega] at b
    rw [←a]
    exact b
  intro k
  rw [rules,age,age,s k,←y]
  omega

theorem entry (p : Plan.Target) (w : Word) :
    tape p w (writer p)=[true] ∧ tape p w (writer p+1)=serial w := by
  rw [tape,tape,start,charged,reset]
  exact ⟨rfl,rfl⟩

theorem loaded (g : Installed p w c) :
    Chorus.Ticket c (rules p w) (writer p) (age p w (writer p)) ∧
      fetch c (rules p w) (age p w (writer p)) (writer p)=serial w ∧
      c.E+age p w (writer p+1)=Queue.launch (3*writer p+3) (serial w) ∧
      (∀d,c.RawMove (rules p w) (c.row (age p w (writer p))) d ↔
        age p w (writer p)+d=age p w (writer p+1)) :=
  sendsAt (u:=[]) (v:=serial w) g (entry p w).1 (entry p w).2

theorem sameShape (p : Plan.Target) (h : w.length=v.length) : rules p w=rules p v := by
  apply List.ext_getElem
  · simp [rules,shape,source]
  intro i a b
  simp only [rules,shape,List.getElem_map,List.getElem_ofFn,source,rule]
  split
  · rfl
  split
  · rfl
  split
  · rw [length,length,h]
  rfl

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
