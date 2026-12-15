import Rule30.CompassQueueFlareClock
import Rule30.CompassQueueEncoding

/-! Any finite spacer between the four armed cells and any
retained Queue tap. The exteriors are fixed for all spacers,
programs, inputs and positive flight distances. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Pulse (Word)
open CTS (Program initial next)
open Plan (Target)
open Center.Reverse (word)

def cut (n : Nat) (v : Word) := site n+4+↑v.length
def offset (p : Program) (n k : Nat) (v : Word) := cut n v-(panel p).tap k

def row (p : Program) (w : Word) (n k : Nat) (v : Word) : Row := fun i =>
  if i<site n+4 then bit (47+(i-site n))
  else if i<cut n v then v[(i-(site n+4)).toNat]?.getD false
  else install p 0 w (i-offset p n k v)

theorem ready (p : Program) (w : Word) (n k : Nat) (v : Word) :
    Armed (row p w n k v) (site n) := by
  have z (i : Int) (s : i<site n+4) :
      row p w n k v i=bit (47+(i-site n)) := by rw [row,if_pos s]
  constructor
  · exact fun i hi => z i (by omega)
  rw [word,z _ (by omega),word,z _ (by omega),word,z _ (by omega),word,z _ (by omega),word,
    show 47+(site n-site n)=(47:Int) by omega,
    show 47+(site n+1-site n)=(48:Int) by omega,
    show 47+(site n+1+1-site n)=(49:Int) by omega,
    show 47+(site n+1+1+1-site n)=(50:Int) by omega]
  decide

theorem retained (p : Program) (w : Word) (n k : Nat) (v : Word)
    (i : Int) (h : (panel p).tap k≤i) :
    row p w n k v (offset p n k v+i)=install p 0 w i := by
  rw [row,if_neg (by unfold offset cut;omega),if_neg (by unfold offset;omega),
    show offset p n k v+i-offset p n k v=i by omega]

def mount (p : Program) (w : Word) (n k : Nat) (v : Word) : Mount p w where
  x := row p w n k v
  n := n
  k := k
  d := offset p n k v
  armed := ready ..
  gap := by unfold offset cut;omega
  keep := retained p w n k v

def edge : Period where
  bits := List.ofFn fun j : Fin 143 => bit (50-↑j.val)
  positive := by rw [List.length_ofFn];decide

theorem edge_read (k : Nat) : edge.read k=bit (50-↑k) := by
  simp only [edge,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  exact same (by omega)

def endSite (p : Program) (n k : Nat) (v : Word) :=
  offset p n k v+stop p

theorem blank (p : Program) (w : Word) (n k : Nat) (v : Word)
    (i : Int) (h : endSite p n k v<i) : row p w n k v i=false := by
  have s := (panel p).geometry k
  have a : (panel p).source= -2 := rfl
  have e : cut n v≤i := by unfold endSite offset stop at h;omega
  rw [row,if_neg (by unfold cut at e;omega),if_neg (by omega)]
  exact outside _ _ _ (.inr (by unfold endSite at h;omega))

def patch (p : Program) (n k : Nat) (v w : Word) :=
  List.ofFn fun i : Fin (endSite p n k v+1-(site n+4)).toNat =>
    row p w n k v (site n+4+↑i.val)

def code (p : Program) (n k : Nat) (v : Word) : Encoding where
  left := edge
  right := Watched.code.right
  start _ := site n+4
  data := patch p n k v

theorem encoded (p : Program) (w : Word) (n k : Nat) (v : Word) :
    (code p n k v).row w=row p w n k v := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [row,if_pos h,edge_read]
    congr 1
    omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show site n+4+↑(i-(site n+4)).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [blank _ _ _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem detector (p : Program) (w : Word) (n k : Nat) (v : Word) :
    rings ((code p n k v).row w) ↔ ∃ j,low ((code p n k v).row w) (site n) j := by
  rw [encoded]
  exact (ready ..).heard

theorem observer (p : Target) (w : Word) (n k : Nat) (v : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ j,(mount p.prog w n k v).clock.Report p.prog.size (data p.prog).length p.mark.val j
        (Tower.reference ((code p.prog n k v).row w) (offset p.prog n k v)) := by
  rw [encoded]
  exact Mount.observer (mount p.prog w n k v)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
