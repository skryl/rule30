import Rule30.PacketTargetRun

/-!
One tick before writing, the old target is still present, paired
with a one. A single-site replacement here is an independent target
substitution. All four possible pairs after the update are legal inputs
to the 13-digit transfer.
-/
namespace Rule30.Diagonal.Packets
open Sections
open GrowingWord (append put)

structure Pending (u : Tape) (n : Nat) (y d : Bool) (t : Tape) : Prop where
  active : Active (turn u) n
  key : classify (turn u (n-1)) = finalKey y
  tail : drop u n = put (true,d) (supply t)

variable {u t : Tape} {n : Nat} {x b d y : Bool}

theorem Pending.ready (h : Pending u n y d t) : u n = (true,d) := congrFun h.tail 0

theorem Pending.write (h : Pending u n y d t) :
    Linked (turn u) n (outPair y d) t := by
  refine ⟨h.active,supply_iff.mpr ⟨?_,?_⟩⟩
  · have e := Sections.cut u (n-1)
    rw [Nat.sub_add_cancel h.active.pos,h.key,h.tail] at e
    have a := congrFun e 0
    rw [drop,Nat.add_zero,enc,GrowingWord.put] at a
    rw [a]
    cases y <;> cases d <;> rfl
  · rw [(inverse u).1]
    funext i
    have e := congrFun h.tail (i+1)
    rw [drop,GrowingWord.put,show n+(i+1)=n+1+i by omega] at e
    exact e

theorem Pending.edit (h : Pending u n y d t) (z : Bool) :
    Pending (Packets.edit u n z) n y z t := by
  have a : Same n u (Packets.edit u n z) := fun _ hi => (if_neg (Nat.ne_of_lt hi)).symm
  constructor
  · exact h.active.prefix a.step
  · rw [← a.step _ (Nat.sub_lt h.active.pos (by decide)),h.key]
  · funext i
    cases i with
    | zero => simp [drop,Packets.edit,GrowingWord.put]
    | succ i =>
      rw [drop,Packets.edit,if_neg (by omega)]
      exact congrFun h.tail (i+1)

theorem Stage.pending (h : Stage u n x b d t) :
    Pending (powers u 83) (n+228) (!(x && b)) d (feed t) := by
  constructor
  · exact h.write.active
  · have e := h.window.keys 84 (by decide)
    rw [show 84=83+1 by decide,keys,schedule,List.cons.injEq] at e
    have f := e.1
    rw [profile,if_pos (by decide)] at f
    have a : Forward.act (nandCode b) x = !(x && b) := by cases b <;> cases x <;> decide
    rw [a] at f
    rw [show n+228-1=n+227 by omega]
    exact f
  · have inv := (invert (schedule true 84) (append (relay (!d,d)) (feed t))).2
    change GrowingWord.scan zero (applyKeys (schedule true 83) (preload d t)) =
      append (relay (!d,d)) (feed t) at inv
    rw [← GrowingWord.start] at inv
    have s := congrArg undo inv
    rw [(inverse _).1] at s
    rw [past_data _ _ _ (by omega),show n+228-1=n+227 by omega,h.window.keys _ (by decide),
        common _ (by decide),h.load,s]
    let v := append (relay (!d,d)) (feed t)
    have zeroDrop : drop v 0 = append (relay (!d,d)) (feed t) := by
      funext i
      rw [drop,Nat.zero_add]
    have q := (supply_iff.mp zeroDrop).2
    funext i
    cases i with
    | zero => cases d <;> rfl
    | succ i =>
      have a := congrFun q i
      rw [drop,Nat.zero_add,Nat.add_comm 1] at a
      exact a

/-- A physical replacement of the low bit when the high bit is one
preserves every other digit on that diagonal. -/
theorem single_edit {r : Row} {s : Nat} (g : Blank r)
    (h : pairAt r (s+1) n = (true,d)) (z : Bool) :
    Sweep.branch r (s+1) n (true,z) (s+1) = edit (pairAt r (s+1)) n z := by
  let q := pairAt r (s+1)
  let v := Sweep.branch r (s+1) n (true,z) (s+1)
  have hit : v n = (true,z) := Sweep.written _ _ _ _
  have same : drop (undo v) (n+1) = drop (undo q) (n+1) := by
    funext i
    unfold v q
    rw [Sweep.changed g,g.advance,(inverse _).1,drop,drop,
        Sweep.splice_input,if_neg (by omega)]
  have e (u : Tape) : drop u (n+1) =
      enc (classify (u n)) (drop (undo u) (n+1)) := by
    have a := Sections.cut (undo u) n
    rwa [(inverse _).2] at a
  have a : drop v (n+1) = drop q (n+1) := by
    rw [e v,e q,hit,same,show q n=(true,d) from h]
    rfl
  funext i
  rw [edit]
  by_cases eq : i=n
  · rw [eq,if_pos rfl];exact hit
  rw [if_neg eq]
  by_cases lt : i<n
  · rw [Sweep.changed g,Sweep.splice_before _ _ _ _ lt,← g.advance]
  have f := congrFun a (i-(n+1))
  rw [drop,drop,show n+1+(i-(n+1))=i by omega] at f
  exact f

end Rule30.Diagonal.Packets
