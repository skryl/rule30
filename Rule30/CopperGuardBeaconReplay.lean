import Rule30.CopperGuardBeaconCopy

/-!
On one fixed mounted orbit there are arbitrarily late physical
copies of the complete execution for every other input to the
same table. Moves have new timings. All parsed tapes and all
literal head bits are preserved, including the terminal bit.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live)
open GuardSentinel (input socket film real)

variable (p : Program) (w v : Word)

def alignedStart := fits (board p w) (socket p w).prog (input p v)
def replica := copy (board p w) (socket p w).prog (input p v)

theorem arbitrarilyLate (limit : Nat) : ∃ r,limit<r ∧ alignedStart p w v r :=
  ample _ _ _ (width _) _

theorem after (r j : Nat) : r<replica p w v r j := future _ _ _ _ _

variable {r j t : Nat}

theorem replicaRow (f : alignedStart p w v r) (a : Visit p v j t) :
    let x := film p w (replica p w v r j)
    let s := state (socket p v).prog (input p v) j
    (∀ k y,parse (board p w) (socket p w).width x k y=true ↔ r+j=k ∧ y=s.tape) ∧
      x ((board p w).tap (r+j+1))=film p v t ((board p v).tap (j+1)) ∧
      (on p w (replica p w v r j) ↔ on p v t) := by
  have e := (authentic p v a).1
  have g := copyRoom _ _ _ f e
  dsimp only
  rw [on,on,real,real,←board,←board]
  refine ⟨parsed _ g,?_,?_⟩
  · rw [replica,copy,rawHead]
    have l := (physical p v a).2.1
    rw [real] at l
    exact l.symm
  rw [(authentic p v a).2,replica,copy,date,instant,signal,signal]
  rfl

theorem replicaEdge (f : alignedStart p w v r) (a : Visit p v (j+1) t) :
    let u := replica p w v r j
    ∃ d,0<d ∧ (∀ b,edge p w u b ↔ b=d) ∧ u+d=replica p w v r (j+1) := by
  unfold edge
  dsimp only
  rw [real]
  exact copyMove (board p w) (socket p w).prog (input p v) ((socket p w).loaded _) f
    (authentic p v a).1

theorem replicaHalt (a : Visit p v j t) (h : ∀ d,¬edge p v t d) (r d : Nat) :
    ¬edge p w (replica p w v r j) d := by
  obtain ⟨g,rfl⟩ := authentic p v a
  have e : (state (socket p w).prog (input p v) j).tape=[] := by
    apply Decidable.byContradiction
    intro z
    obtain ⟨b,m⟩ := (edgeIff p v j g).mpr z
    exact h b m
  rw [edge,real,replica,copy,e]
  exact still _ _ _ _

theorem replicaPath (f : alignedStart p w v r) {d : Nat} (a : Visit p v (j+d) t) :
    Travel p w (replica p w v r j) d (replica p w v r (j+d)) := by
  induction d generalizing t with
  | zero => exact .zero
  | succ d ih =>
    have h := (authentic p v a).1
    have e := trace p v (j+d) (fun k l => h _ (by omega))
    obtain ⟨m,_,b,g⟩ := replicaEdge p w v (j:=j+d) f a
    rw [←Nat.add_assoc,←g]
    exact .step (ih e) ((b m).mpr rfl)

end Rule30.Copper.GuardBeacon
