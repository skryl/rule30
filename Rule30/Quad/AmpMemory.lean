import Rule30.Quad.AmpInput

/-!
A single diagnostic change of an addressed record before its write.
The changed record and every older one still issue fully legal pairs
of writes at all returns. The parity of the two changes selects which
way the whole subsequent computation goes, with all data retained.
-/
namespace Rule30.Quad.Amp
open Ruler

def revise (q : Bool) (w : List Op) (n : Nat) (u v : Bool) : Row :=
  alter (frame (initial q w) (epoch n)) (slot n) (record w n).d u v

variable {n m i k : Nat}

theorem revise_above (q : Bool) (w : List Op) (n : Nat) (u v : Bool) :
    ∀ j>slot n, revise q w n u v j=frame (initial q w) (epoch n) j := by
  intro j h
  rw [revise,alter,if_neg (by omega),if_neg (by omega),if_neg (by omega),Bool.xor_false]

theorem revise_cap (q : Bool) (w : List Op) (n : Nat) (u v : Bool) :
    Cap (revise q w n u v) := by
  have g := (cap q w).shift (epoch n)
  have b := slot_le n
  exact ⟨(revise_above _ _ _ _ _ _ (by omega)).trans g.1,fun j h =>
    (revise_above _ _ _ _ _ _ (by omega)).trans (g.2 _ h)⟩

theorem revise_run (q : Bool) (w : List Op) (u v : Bool) (e : level n<k) :
    Machine (frame (revise q w n u v) (8*k-epoch n))
      (cursor 0 k) (cue w q k ^^ (u ^^ v)) (w.drop k) := by
  have z : level n+1+(k-(level n+1))=k := by omega
  have a := (active q w n).alter u v
  rw [Bool.xor_assoc,show slot n-14=cursor 0 (level n+1) by unfold slot cursor;omega] at a
  change Machine (frame (revise q w n u v) 8) (cursor 0 (level n+1))
    (cue w q (level n+1) ^^ (u ^^ v)) ((w.drop (level n)).drop 1) at a
  have d := a.run (k-(level n+1))
  rw [←add,show 8+8*(k-(level n+1))=8*k-epoch n by unfold epoch;omega,
    show cursor (cursor 0 (level n+1)) (k-(level n+1))=cursor 0 k by unfold cursor;omega,
    List.drop_drop,List.drop_drop,z,cue_flip,←cue_add,z] at d
  exact d

/-- Read all addresses at any later epoch following one change at n.
This includes the first pair, its post-write command and a second
pair using that new command at each of the sites. -/
theorem revise_all (q : Bool) (w : List Op) (u v : Bool) (e : n≤m) :
    let y := frame (revise q w n u v) (epoch m-epoch n)
    Station y (slot n) (signal w q n ^^ u) ((record w n).change v) (receiver w n) ∧
    (∀ i<n,Station y (slot i) (signal w q i) (record w i) (receiver w i)) ∧
    (∀ i,n<i → i≤m → Station y (slot i) (signal w q i ^^ (u ^^ v))
      (record w i) (receiver w i)) := by
  have h := (revise_cap q w n u v).fixed
  have b := reset h e
  refine ⟨((archive q w (Nat.le_refl n)).alter u v).copy (fun _ a => b _ (by omega)),?_,?_⟩
  · intro i hi
    have l := distant hi
    exact (archive q w (Nat.le_of_lt hi)).copy (fun _ a =>
      (b _ (by omega)).trans (revise_above _ _ _ _ _ _ (by omega)))
  intro i lo hi
  have a := (revise_run q w u v (level_lt lo)).station
  rw [List.drop_drop] at a
  apply a.copy
  have r := replay h hi (epoch i-epoch n)
  have u1 := epoch_le hi
  have u2 := epoch_gap lo
  rw [show epoch m-epoch i+(epoch i-epoch n)=epoch m-epoch n by omega] at r
  exact r

/-- When D is zero, the E edit has one-cell support. -/
theorem single (q : Bool) (w : List Op) (a : (record w n).d=false) (j : Int) :
    revise q w n false true j=
      (frame (initial q w) (epoch n) j ^^ decide (j=slot n-4)) := by
  rw [revise,a,alter_literal,toggle]
  by_cases e : j=slot n-4
  · rw [if_neg (by omega),if_pos e,decide_eq_true e]
  rw [if_neg e,ite_self,decide_eq_false e]

/-- Literal coordinates for the ordinary simultaneous reads and both
pairs of writes. The receiver takes the physical E write as input. -/
theorem physical (q : Bool) (w : List Op) (e : i≤m) :
    let t := epoch m
    let j := slot i
    let bit := fun (s : Nat) (k : Int) => run (initial q w) (t+s) (j+k+↑(t+s:Nat))
    let g := record w i
    let r := receiver w i
    let c := bit 0 0
    let p := bit 2 (-4) ^^ g.z
    c=signal w q i ∧ bit 0 (-2)=g.d ∧ bit 0 (-4)=g.e ∧
    bit 2 (-2)=(g.d ^^ !c) ∧ bit 2 (-4)=(g.e ^^ c) ∧
    bit 8 (-14)=p ∧ bit 10 (-16)=(r.d ^^ !p) ∧ bit 10 (-18)=(r.e ^^ p) := by
  have h := archive q w e
  let bit := fun (s : Nat) (k : Int) => run (initial q w) (epoch m+s) (slot i+k+↑(epoch m+s:Nat))
  have a (s : Nat) (k : Int) : bit s k=frame (frame (initial q w) (epoch m)) s (slot i+k) := by
    rw [←add];rfl
  change bit 0 0=signal w q i ∧ bit 0 (-2)=(record w i).d ∧ bit 0 (-4)=(record w i).e ∧
    bit 2 (-2)=((record w i).d ^^ !bit 0 0) ∧ bit 2 (-4)=((record w i).e ^^ bit 0 0) ∧
    bit 8 (-14)=(bit 2 (-4) ^^ (record w i).z) ∧
    bit 10 (-16)=((receiver w i).d ^^ !(bit 2 (-4) ^^ (record w i).z)) ∧
    bit 10 (-18)=((receiver w i).e ^^ (bit 2 (-4) ^^ (record w i).z))
  simp only [a,origin,Int.add_zero,h.armed.port.bits.1]
  exact ⟨True.intro,h.armed.ready.first,h.armed.ready.second,h.armed.write.1,h.armed.write.2,h.handoff⟩

end Rule30.Quad.Amp
