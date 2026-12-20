import Rule30.BobbinRelayRailFifteenBranchPickShort

/-!
A forward cone for a 42-ray strip. Each cell carries two guarantees,
one for high and one for low. Neither is required at the open edge.
Despite that freedom the final trit is determined for 28 ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Cell := Bool × Bool
abbrev Strip := Nat × Nat

def fits (a : Cell) (b : Bool) : Bool := (!a.1 || b) && (!a.2 || !b)
def cell (s : Strip) : Nat → Cell
  | 0 | 1 => (false,false)
  | j+2 => (s.1.testBit j,s.2.testBit j)

def evolve (a b c : Cell) : Cell :=
  let ones := a.1 || b.1
  let zeros := a.2 && b.2
  ((c.1 && zeros) || (c.2 && ones),(c.2 && zeros) || (c.1 && ones))

theorem safe (a b c : Cell) (i j k : Bool)
    (x : fits a i=true) (y : fits b j=true) (z : fits c k=true) :
    fits (evolve a b c) (k ^^ (j || i))=true := by
  rcases a with ⟨a,d⟩
  rcases b with ⟨b,e⟩
  rcases c with ⟨c,f⟩
  revert x y z
  revert i j k a b c d e f
  decide +kernel

def triple (a b : Bool) := if b then hot else if a then warm else cold

theorem decode (x : Tape) (n : Nat) :
    state (push x) (n+2)=triple (x n) (x (n+1)) := by
  have u : (state (push x) (n+2)).bit=x (n+1) := congrFun (RingScan.recover x) _
  have v := open_next (push x) (n+1)
  rw [show (state (push x) (n+1)).bit=x n from congrFun (RingScan.recover x) _,RingScan.recover] at v
  have g (q : Carry) (a b : Bool) (e : q.bit=b) (l : q.opened=(b || a)) :
      q=triple a b := by
    cases q <;> cases a <;> cases b <;> revert e l <;> decide
  exact g _ _ _ u v

def cellOut (s : Strip) (q : Carry) : Prop :=
  ∀ a b : Bool,fits (cell s 42) a=true → fits (cell s 43) b=true → triple a b=q

def follows (s t : Strip) : Prop :=
  ∀ i : Fin 42,cell t (i.val+2)=evolve (cell s i.val) (cell s (i.val+1)) (cell s (i.val+2))

instance (s : Strip) (q : Carry) : Decidable (cellOut s q) := by unfold cellOut;infer_instance
instance (s t : Strip) : Decidable (follows s t) := by unfold follows;infer_instance

def Covered (x : Tape) (n : Nat) (s : Strip) := ∀i<44,fits (cell s i) (x (n+i))=true

variable {x : Tape} {n : Nat} {s t : Strip}

theorem Covered.advance (v : Covered x n s) (f : follows s t) : Covered (push x) n t := by
  intro i hi
  match i with
  | 0 | 1 => rfl
  | j+2 =>
    rw [f ⟨j,by omega⟩,←Nat.add_assoc,push]
    exact safe _ _ _ _ _ _ (v j (by omega)) (v (j+1) (by omega)) (v (j+2) (by omega))

theorem Covered.endBit (v : Covered x n s) {q : Carry} (h : cellOut s q) :
    state (push x) (n+44)=q := by
  rw [show n+44=n+42+2 by omega,decode]
  exact h _ _ (v 42 (by decide)) (v 43 (by decide))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth
