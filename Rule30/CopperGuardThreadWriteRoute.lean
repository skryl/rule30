import Rule30.CopperGuardThreadAlarm

/-!
The prior and regenerated writes are decoded on this same orbit.
Both sides of each append are matched to the full moving tape.
All of these writes precede the altered-cell comparison.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

open Queue.Binary (parse)

def Reads (s j : Nat) (b : Bool) (i : Nat) (w : Word) :=
  let c := board s j b
  parse c (rig s).socket.width (c.row (stamp s j b i)) i w=true

def Issued (s j : Nat) (b : Bool) (i : Nat) :=
  (∃ w, Reads s j b (4*i) (true::w) ∧ Reads s j b (4*i+1) (w++Siren.encode A)) ∧
  tick s j b (4*i+1)<T s ∧
  ∀ t≤tick s j b (4*i+1), edited s j b t=run (row s j b) t ∧
    ¬Watched.alarm.fires (run (row s j b) t)

variable (s j : Nat) (h : j≤s)
include h

theorem before (b : Bool) : tick s j b (rank s)<T s := by
  cases b
  · exact (during s j h).1
  exact Nat.lt_trans (quietEarlier s j h) (during s j h).1

theorem issued (b : Bool) (i : Nat) (a : 4*i+1<rank s) (e : Printed s j b i) :
    Issued s j b i := by
  obtain ⟨w,u,v⟩ := e
  have f := Nat.lt_trans (earlier s j h b a) (before s j h b)
  refine ⟨⟨w,?_,?_⟩,f,?_⟩
  · rw [←u];exact (advance s j h b _).2.1
  · rw [←v];exact (advance s j h b _).2.1
  intro t l
  have g : t<(rig s).socket.tick := Nat.lt_of_le_of_lt l f
  exact ⟨by rw [edited,Rail.edited,if_pos g];rfl,
    (rig s).silent (input s j b) _ (by rw [Rail.afterContact];omega)⟩

theorem writes (k : Nat) (a : k≤j) :
    let u := 4*k+1
    let v := span s j+4*k
    4*u+1<4*choice j ∧ 4*choice j<4*v ∧ 4*v+1<4*test s ∧
    tick s j false (4*u)=tick s j true (4*u) ∧
    tick s j false (4*u+1)=tick s j true (4*u+1) ∧
    (∀ d, (rig s).sample (input s j false) (4*u) d=
      (rig s).sample (input s j true) (4*u) d) ∧
    ∀ b, Issued s j b u ∧ Issued s j b v := by
  have u := timing s j h
  dsimp only
  have e : 4*(4*k+1)+1<4*choice j := by unfold choice;omega
  refine ⟨e,by omega,by omega,timingPair _ _ _ (by omega),
    timingPair _ _ _ (by omega),common _ _ h _ (by omega),?_⟩
  intro b
  have f : test s<meet s := by unfold meet;omega
  exact ⟨issued s j h b _ (by unfold rank;omega) (supplied _ _ _ b a),
    issued s j h b _ (by unfold rank;omega) (rewritten _ _ _ h b a)⟩

theorem later (k : Nat) (a : k≤s) :
    Issued s j false (test s+4+4*k) := by
  let i := test s+4
  have p : i%4=1 := by unfold i test;omega
  have q : 4*(test s+4+4*k)+1<rank s := by unfold rank meet;omega
  apply issued _ _ h _ _ q
  let v := some false::some false::some false::(buffer (s-k)++[none]++buffer k)
  apply printed _ _ _ _ (by unfold test;omega) v
  have f : buffer (s+1)=buffer k++buffer (s-k+1) := by
    rw [buffers,show k+(s-k+1)=s+1 by omega]
  rw [Nat.mul_add,show 4*(4*k)=16*k by omega,shift,markerStep _ _ h,f,
    List.append_assoc,through _ _ p]
  have e : buffer (s-k+1)=plain A++buffer (s-k) := List.map_append
  rw [e]
  unfold v
  simp only [List.append_assoc]
  rfl

end Rule30.Copper.GuardThread
