import Rule30.CompassBellApertureSevenCircuitScan

namespace Rule30.Watched.Control.Seven.Edge.ScanHead
open Scan

def Seen (w : List Bool) (d : Nat) (b : Bool) :=
  ∃ j, d≤j ∧ Active d (binary b false) (iterateSource CTS.next (start w) j) ∧
    ∀ i<j,¬reader.Mark (iterateSource CTS.next (start w) i)

theorem observe (w : List Bool) (d i : Nat) (l : 0<i) (p : d+i<extent w d)
    (q : ∀ j≤d,¬alarm.fires (run (Edge.seed w) j)) :
    Seen w d (run (Edge.seed w) d (1+↑i)) := by
  have ready (j : Nat) (a : j<d) : requested w j=false := by
    have h : Live j (run (Edge.seed w) j) :=
      ⟨Duet.Loop.naturalLeft (leading w).stable (fun k u => q _ (by omega)),q _ (by omega)⟩
    exact Bool.eq_false_iff.mpr (fun e => q (j+1) (by omega) ((nextAlarm h).mpr e))
  obtain ⟨n,s,u,g,z⟩ := Edge.track w d ready
  obtain ⟨k,c,a,b⟩ := visit (s:=s) (d+i) p
  have v : s (d+i)=binary (run (Edge.seed w) d (1+↑i)) false := by
    have e : s (d+i)=binary (bit (s (d+i))) (tag (s (d+i))) :=
      (show ∀ x : Digit,x=binary (bit x) (tag x) by decide) _
    rw [z.data,z.marks,decide_eq_false (by omega : ¬d+i=d)] at e
    exact e
  have r := g.add a
  refine ⟨n+k,by omega,?_,fun j h => r.avoid h⟩
  have y := r.arrive 0
  rw [Nat.add_zero] at y
  rw [y,←v]
  exact b

end Rule30.Watched.Control.Seven.Edge.ScanHead

namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop

def source (N : Nat) (a b : Bool) :=
  List.ofFn (fun i : Fin (126+15*N) => flight N a b (2+↑i.val))

theorem seedFlight (N : Nat) (a b : Bool) : seed (source N a b)=flight N a b := by
  funext i
  have l : (source N a b).length=126+15*N := List.length_ofFn
  by_cases p : i<2
  · rw [outside _ _ _ _ (by omega),seed]
    by_cases e : i<1
    · rw [if_pos e]
    rw [show i=1 by omega]
    rfl
  by_cases q : i≤15*N+127
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=2+↑j := ⟨(i-2).toNat,by omega⟩
    rw [Edge.literal _ _ (by omega)]
    simp [source]
  rw [outside _ _ _ _ (by omega)]
  exact clear _ 0 i (by omega)

theorem sourceMark (N : Nat) (a b : Bool) :
    Halts CTS.next Edge.target.marked (start (source N a b)) := by
  apply (Edge.alarm_iff _).mp
  rw [encoded,seedFlight]
  exact ⟨_,(natural N a b).1⟩

theorem command (N n : Nat) (a b : Bool) (u : n<N) (k : Slot) :
    ScanHead.Seen (source N a b) (instant n k.val) (output a b k.val) := by
  let i := 15*(N-n-1)+offset k.val
  have nz : 0<offset k.val := (show ∀ p : Slot,0<offset p.val by decide +kernel) k
  have bound : offset k.val≤29 := (show ∀ p : Slot,offset p.val≤29 by decide +kernel) k
  have l : (source N a b).length=126+15*N := List.length_ofFn
  have z := fits (source N a b)
  have p : instant n k.val+i<extent (source N a b) (instant n k.val) := by
    unfold extent i;omega
  have t : instant n k.val<time N := by
    have g := timeStep n k
    have h := finishes n k
    have v := (bounds k a b).2.2.2.2.2
    unfold time at *
    omega
  have r := ScanHead.observe (source N a b) _ i (by unfold i;omega) p (by
    intro j v;rw [seedFlight];exact (information N a b).1 _ (by omega))
  rw [seedFlight,show (1+↑i:Int)=contact (N-n-1) k.val by unfold i contact;omega,
    ((chain N a b).2.1 n u k).current] at r
  exact r

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
