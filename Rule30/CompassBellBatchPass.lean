import Rule30.CompassBellBatchAlarm

/-!
A generation invariant for the actual tag and Rule 30 rows.
After a complete unmarked generation the source has the halved
records and the physical register is reset with the remaining
program in place. No intermediate row is edited.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch

open Watched.Control (Gap input)
open Watched.Control.Store (Held)

structure Pass (xs : Inputs) (d j : Nat) (ps : Counts) : Prop where
  clear : Clear (source xs) j (start (queues ps))
  cut : ∃ u, schedule xs=u++rounds d ps ∧ Xor.Quiet u ∧ Xor.duration u=j

variable {xs : Inputs} {d j : Nat} {ps : Counts}

theorem enter (xs : Inputs) :
    Pass xs (depth xs) (packet xs).length (counts xs) := by
  refine ⟨(generate xs).whole,?_⟩
  cases xs with
  | nil => exact ⟨[],by simp [schedule,depth,width,counts,rounds,scan],by simp [Xor.Quiet],rfl⟩
  | cons p xs => exact ⟨[loadPair (p::xs)],rfl,by simp [Xor.Quiet,loadPair],rfl⟩

theorem Pass.register (h : Pass xs d j ps) :
    ∃ z, Held z false ∧ Gap (board xs) (100*j) (input (Xor.program (rounds d ps)) z) := by
  obtain ⟨u,k,g,rfl⟩ := h.cut
  have v := ready xs
  rw [k,Xor.valid_append] at v
  rw [installed,k]
  exact Xor.resume _ _ g v.1

theorem Pass.next (h : Pass xs (d+1) j ps) (q : Xor.Quiet (scan ps)) :
    Pass xs d (j+(queues ps).length) (ps.map half) := by
  refine ⟨h.clear.add (requeue ps q).whole,?_⟩
  obtain ⟨u,k,g,rfl⟩ := h.cut
  exact ⟨u++scan ps,by rw [k,rounds,List.append_assoc],(Xor.quiet_append ..).mpr ⟨g,q⟩,
    by rw [Xor.append,scan_size]⟩

theorem queues_append (ls rs : Counts) : queues (ls++rs)=queues ls++queues rs := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    obtain ⟨m,n⟩ := p
    rw [List.cons_append,queues,ih,queues,List.append_assoc]

variable {ls rs : Counts} {m n : Nat}

theorem Pass.arrive (h : Pass xs (d+1) j (ls++(m,n)::rs)) (q : Xor.Quiet (scan ls)) :
    Clear (source xs) (j+(queues ls).length)
      (start (queue m n++queues rs++queues (ls.map half))) := by
  have g := h.clear
  rw [queues_append,queues] at g
  exact g.add (requeue ls q _)

theorem Pass.stream (h : Pass xs (d+1) j (ls++(m,n)::rs)) (q : Xor.Quiet (scan ls)) :
    ∃ u v, schedule xs=u++probe (m,n)::v ∧ Xor.Quiet u ∧
      Xor.duration u=j+(queues ls).length := by
  obtain ⟨u,k,g,rfl⟩ := h.cut
  rw [rounds,scan,List.map_append,List.map_cons] at k
  refine ⟨u++scan ls,scan rs++rounds d ((ls++(m,n)::rs).map half),?_,
    (Xor.quiet_append ..).mpr ⟨g,q⟩,by rw [Xor.append,scan_size]⟩
  simp only [k,scan,List.append_assoc,List.cons_append]

def endStep (j : Nat) (ls : Counts) (m n : Nat) :=
  j+(queues ls).length+span m n-1

theorem Pass.head (h : Pass xs (d+1) j (ls++(m,n)::rs)) (q : Xor.Quiet (scan ls)) :
    Mark (At (source xs) (endStep j ls m n)) ↔ low m≠low n := by
  have a := h.arrive q
  by_cases b : low m=low n
  · rw [List.append_assoc (queue m n)] at a
    have g := a.add ((sameReads m n ((digit _ _).mp b)) _)
    exact iff_of_false (g.quiet (by rw [length,endStep,span];omega)) (by simp [b])
  obtain ⟨v,p⟩ := differentReads m n (mt (digit _ _).mpr b)
  rw [queue,List.append_assoc (front m n),List.append_assoc (front m n)] at a
  have z := a.add (p _)
  rw [List.append_assoc stop,List.append_assoc stop] at z
  have l := length m n
  rw [queue,List.length_append,show stop.length=3 from rfl] at l
  rw [show endStep j ls m n=j+(queues ls).length+(front m n).length+2 by unfold endStep;omega]
  exact iff_of_true (z.transfer (rings _)).1 b


/-- The two independently prepared digits meet at sites −1 and 2.
At the last source step of this record, the actual mark predicate
is the value of the XOR cell. The detector has stayed quiet up to
this tick. -/
theorem Pass.sync (h : Pass xs (d+1) j (ls++(m,n)::rs)) (q : Xor.Quiet (scan ls)) :
    let k := endStep j ls m n
    let z := run (board xs) (100*k-4*(low n).toNat)
    z (-1)=low n ∧ z 2=low m ∧
      (run (board xs) (100*k) 2=true ↔ Mark (At (source xs) k)) ∧
      ∀ t<100*k, ¬Watched.alarm.fires (run (board xs) t) := by
  obtain ⟨u,v,r,g,c⟩ := h.stream q
  have a := ready xs
  rw [r] at a
  have e : 100*endStep j ls m n-4*(low n).toNat =
      100*Xor.duration u+Xor.meet (probe (m,n)) := by
    rw [c,endStep,Xor.meet,Xor.pre,probe,span]
    dsimp
    cases low n <;> simp <;> omega
  have z := Xor.operands u v _ g a
  have y := Xor.output u v _ g a
  have b : endStep j ls m n=Xor.duration u+(probe (m,n)).pad-1 := by rw [c];rfl
  dsimp only
  rw [installed,r,e,h.head q,b,y.1]
  refine ⟨z.1,z.2,?_,y.2⟩
  change ((low m ^^ low n)=true ↔ low m≠low n)
  cases low m <;> cases low n <;> decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch
