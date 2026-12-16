import Rule30.CompassQueueFlareSpoolToggleRead

/-! At every generated singleton contact, a single current cell holds the last remaining symbol of an arbitrarily long generated suffix. Editing it toggles both the entire subsequent computation and the physical alarm. This is an intervention theorem. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

open Drift.Scan.Switch (pulse caught joins stopped silent fired)

variable {n s p r j t : Nat} {b : Bool}

def command (s : Nat) := 2*s-1

theorem emitted (n : Nat) (b : Bool) (u : s≤limit n) (g : n+2≤s) :
    sample (edited n b s) n (2*n+2)=low (pad n ++ [false,!b]) := by
  rw [trajectory u (.inl (by unfold limit;omega)),spliced,if_pos (by omega)]
  exact (posted n b).1

theorem before (n : Nat) (b : Bool) (u : s≤limit n) (g : n+2≤s) :
    source n b (command s)=high (pad (limit n-s) ++ [!b]) := by
  have v := difference n (limit n-s) (by unfold limit;omega) b
  dsimp only at v
  have e : command s=2*(limit n-1-(limit n-s))+1 := by unfold command;omega
  have l : openAt n b (limit n-1-(limit n-s)) := .inl (by omega)
  rw [e,single_at l,single,if_neg (by omega),if_neg (by omega)]
  rw [single_at l,single,if_neg (by omega),if_neg (by omega)] at v
  rw [←v]
  rfl

theorem edit (n : Nat) (b : Bool) (u : s≤limit n) (g : n+2≤s) :
    let f := edited n b s
    let q := limit n-s
    let j := command s
    let t := testAt s
    contact f j=t ∧ f t=Copy.flip (path n b t) (line q) ∧
    path n b t (line q)=(!b) ∧ f t (line q)=b ∧
    CTS.next (sample f n (j-1))=high (pad q ++ [!b]) ∧
    sample f n j=high (pad q ++ [b]) := by
  dsimp only
  have a : command s=2*(s-1)+1 := by unfold command;omega
  have p : path n b (testAt s) (line (limit n-s))=(!b) := by
    cases b
    · exact (Drift.Scan.Switch.comparison u).2
    exact (Drift.Scan.Switch.comparison u).1
  have v : edited n b s (testAt s)=Copy.flip (path n b (testAt s)) (line (limit n-s)) :=
    changed (limit n) s b
  refine ⟨?_,v,p,?_,?_,?_⟩
  · rw [a,time_single u (.inl (by omega)),Nat.sub_add_cancel (by omega)]
  · rw [v,Copy.flip,if_pos rfl,p,Bool.not_not]
  · rw [trajectory u (.inl (by unfold command;omega)),spliced,if_pos (by unfold command;omega),
      ←succ,Nat.sub_add_cancel (by unfold command;omega),before n b u g]
  rw [trajectory u (.inl (by unfold command;omega)),spliced,if_neg (by unfold command;omega),
    before n (!b) u g,Bool.not_not]

theorem terminal (n : Nat) (b : Bool) (u : s≤limit n) :
    let f := edited n b s
    contact f (2*limit n-1)=testAt (limit n) ∧
    sample f n (2*limit n-1)=high [b] := by
  dsimp only
  constructor
  · rw [show 2*limit n-1=2*(limit n-1)+1 by unfold limit;omega,
      time_single u (.inl (by unfold limit;omega)),Nat.sub_add_cancel (by unfold limit;omega)]
  rw [trajectory u (.inl (by omega)),spliced,if_neg (by unfold limit at *;omega),
    (posted n (!b)).2.2,Bool.not_not]

theorem reread (n : Nat) (b : Bool) (u : s≤limit n) :
    let f := edited n b s
    let k := limit n
    f (testAt k) 10=b ∧ (s<k → f (start k) 21=(!b)) := by
  dsimp only
  by_cases e : s=limit n
  · subst s
    have v := changed (limit n) (limit n) b
    rw [lineAt,Nat.sub_self,show line 0=10 by decide] at v
    have p := (written n b).2.2.2.2.2.2
    change run (route (limit n) b) (testAt (limit n)) 10=(!b) at p
    rw [edited,v,Copy.flip,if_pos rfl,p,Bool.not_not]
    exact ⟨rfl,fun h => False.elim (by omega)⟩
  have l : s<limit n := by omega
  cases b
  · obtain ⟨z,w⟩ := towards l (Nat.le_refl (limit n))
    rw [Nat.sub_self,early,show point 0=21 by decide,Bool.and_eq_true] at z
    have d := w.1
    rw [Nat.sub_self,late,show line 0=10 by decide,Bool.and_eq_true,Bool.not_eq_true'] at d
    exact ⟨d.1,fun _ => z.1⟩
  obtain ⟨g,h⟩ := fixed u l
  have x := g.1 (21-286*↑(limit n-s:Nat)) (by omega)
  have y := h.1 (10-286*↑(limit n-s:Nat)) (by omega)
  rw [field,slide,Int.sub_add_cancel,same (j:=59) (by omega)] at x
  rw [field,slide,Int.sub_add_cancel,same (j:=126) (by omega)] at y
  exact ⟨y.trans (by decide),fun _ => x.trans (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle
