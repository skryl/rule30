import Rule30.CompassBellCrestRelayMarker
import Rule30.CompassBellCrestTempoFieldCarryPhaseSimulation

/-! The row determines the complete source state, including on the
unbounded growing miss branch. The blank eastern side allows a
common number of ticks to be undone. The unique western key then
forces equal dates and lengths. Matching jobs force equal operands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

open Bell.Crest.Scan
open Rule30.HiddenTile.Pine (put)

theorem edge (j : Int) (b : Bool) (y : Row) (n : Nat) :
    push j b (n+1) y (j-2)=true := by
  induction n generalizing y with
  | zero =>
    rw [push,push,Int.natCast_zero,Int.sub_zero,put,if_neg (by omega),Int.sub_self]
    cases b <;> decide
  | succ n ih => rw [push,ih]

theorem pin (u : List Card) (h : 0<u.length) :
    Relay.End (board u false) (Carry.start u-2) := by
  cases u with
  | nil => simp at h
  | cons c u =>
    constructor
    · rw [board,if_pos (by omega),build,prepare,Carry.start]
      exact edge _ _ _ 1099
    intro i l
    rw [board]
    by_cases p : i<Carry.start (c::u)
    · rw [if_pos p,show i=Carry.start (c::u)-1 by omega,Carry.start,shielded]
    rw [if_neg p]
    simp

theorem boundary (w : Word) : Relay.End (seed w) (Carry.start (deck w)-2) := by
  rw [seed,encoded]
  exact pin (deck w) (by rw [count];omega)

variable {w v : Word} {i j n : Nat} {a : Bool} {x : Row}

theorem identify (l : w.length=v.length) (u : Ready x n (remaining w) a)
    (r : Ready x n (remaining v) a) : w=v := by
  induction w generalizing v a x with
  | nil => cases v <;> simp_all only [List.length_nil,List.length_cons,Nat.zero_ne_add_one]
  | cons b w ih =>
    cases v with
    | nil => simp at l
    | cons c v =>
      rw [List.length_cons,List.length_cons] at l
      have ll : w.length=v.length := by omega
      change Ready x n (toggle b::remaining w) a at u
      change Ready x n (toggle c::remaining v) a at r
      have same : slot n (toggle b::remaining w)=slot n (toggle c::remaining v) := by
        simp [slot,remaining,cards,ll]
      have e := ((installed u).cells false).2
      rw [same,((installed r).cells false).2] at e
      change c=b at e
      subst c
      rw [ih ll u.next r.next]

theorem equal (e : seed w=seed v) (l : (deck w).length=(deck v).length) : w=v := by
  have a := physical w
  have b := physical v
  have g : w.length=v.length := by rw [count,count] at l;omega
  have q : padding w=padding v := by rw [padding,padding,g]
  rw [deck] at a b
  rw [e,q] at a
  have u := a.prefix (padding v)
  have t := b.prefix (padding v)
  have f : (padding v++remaining w).length=(padding v++remaining v).length := by
    simp [remaining,cards,g]
  rw [f] at u
  exact identify g u t

theorem origin (e : run (seed w) i=seed v) : w=v ∧ i=0 := by
  have f := (physical w).finish
  have a := (physical v).finish.1
  rw [←e,←run_add] at a
  obtain ⟨g,l,_⟩ := Key.unique (Key.starting (base f)) f.1 a
  unfold station at l
  unfold time at g
  exact ⟨equal (by rwa [show i=0 by omega,run] at e) (by omega),by omega⟩

theorem undo (e : run (seed w) i=run (seed v) j) (l : j≤i) : w=v ∧ i=j := by
  rw [show i=i-j+j by omega,run_add] at e
  have a := (boundary w).moves (i-j)
  have b := boundary v
  have q := a.moves j
  rw [e] at q
  have r := q.unique (b.moves j)
  have s : Carry.start (deck w)-2+↑(i-j)=Carry.start (deck v)-2 := by omega
  rw [s] at a
  obtain ⟨g,d⟩ := origin (Bell.Crest.Scan.Relay.back a b e)
  exact ⟨g,by omega⟩

theorem distinct (e : run (seed w) i=run (seed v) j) : w=v ∧ i=j := by
  rcases Nat.le_total j i with l|l
  · exact undo e l
  obtain ⟨g,d⟩ := undo e.symm l
  exact ⟨g.symm,d.symm⟩

theorem functional {s r : Entry} (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨w,i,_,rfl,rfl⟩
  rcases g with ⟨v,j,_,rfl,e⟩
  unfold scene at e
  obtain ⟨rfl,f⟩ := distinct e
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := increasing w l;omega
  · rw [l]
  have := increasing w l
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
