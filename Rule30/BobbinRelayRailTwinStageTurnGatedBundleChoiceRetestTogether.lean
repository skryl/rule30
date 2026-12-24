import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestRecover

/-!
After the fresh test, both generated registers have a common positive
Rule 30 reference tick. Front samples then have linear dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Retest

def wait (m : Nat) := 57+12*m
def lane (n m k : Nat) := cut n m+104+1687*k
def leadCount (m k : Nat) := 76*k-wait m
def backCount (j m k : Nat) := 11*k+gain j m k+wait m

variable {x s : Tape} {n i j B m k r d u : Nat} {a b : Bool}

private theorem attach (u j : Nat) (b : Bool) :
    train pulse [] u++Flip.line b j=Flip.line b (j+u) := by
  induction u with
  | zero => rfl
  | succ u ih => rw [train,List.append_assoc,ih,←Nat.add_assoc,Flip.line]

theorem advance (h : Retained x n (i+u) j b) :
    Retained (steps x (15*u)) n i (j+u) b ∧
      trace (steps x (15*u)) n (15*u)=train pulse [] u := by
  have z : steps x (15*(i+u))=steps (steps x (15*u)) (15*i) := by
    rw [Nat.mul_add,Nat.add_comm (15*i),steps_add]
  have e := h.front.1
  rw [z,Nat.mul_add,Profile.join,reverse_cancel,append_train] at e
  have len (k : Nat) : (train pulse [] k).length=15*k := by rw [train_len];rfl
  obtain ⟨a,t⟩ := List.append_inj e ((size _ _ _).trans (len _).symm)
  have u₁ : At (steps x (15*u)) n (train pulse [] u) := by rw [At,len];exact t
  have u₂ : At (passes (steps x (15*u)) (train pulse [] u).length) n (Flip.line b j) := by
    rw [len,reverse_cancel];exact h.rear
  have v := u₁.extend u₂
  rw [attach] at v
  exact ⟨⟨⟨a,by rw [←z];exact h.front.2⟩,v⟩,t⟩

theorem together (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (u : wait m≤76*k) :
    Retained (steps x 9) (lane n m k) (leadCount m k) (backCount j m k) (flag j m) ∧
      trace (steps x 9) (lane n m k) (15*wait m)=train pulse [] (wait m) := by
  have q := (recover p l v k).1
  rw [show 76*k=leadCount m k+wait m by unfold leadCount;omega] at q
  have h := advance q
  rw [(rewind x m).2,show 15*wait m=depth m+1+9 by unfold wait depth;omega,
    steps_add,cancel] at h
  rw [show 15*wait m=depth m+1+9 by unfold wait depth;omega]
  exact h

theorem waiting (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (u : wait m≤76*k) :
    drop (steps x 9) (lane n m k)=material := by
  have step (k : Nat) (hu : wait m≤76*k) :
      Window (steps x 9) (lane n m k) 1687 Twin.selector := by
    have e := (together p l v hu).2
    have d := (recover p l v k).2
    have q : steps (output x m) (15*wait m)=steps x 9 := by
      rw [(rewind x m).2,show 15*wait m=depth m+1+9 by unfold wait depth;omega,
        steps_add,cancel]
    rw [←q] at e ⊢
    have hd : ∀i<1687,drop (output x m) (lane n m k) i=Twin.selectorBits.testBit i := by
      intro i hi
      rw [lane,d,material,Stage.periodic,Nat.mod_eq_of_lt hi,Twin.selector]
    intro i hi
    change drop (steps _ _) _ i=_
    rw [Repeat.before,e,fillLocalMany hd _ _ hi]
    exact Stream.stable.still _ _ hi
  funext r
  have lr : r%1687<1687 := Nat.mod_lt _ (by decide)
  have e := step (k+r/1687) (by omega) (r%1687) lr
  rw [drop,material,Stage.periodic,show lane n m k+r=lane n m (k+r/1687)+r%1687 by
    unfold lane;omega]
  exact e

theorem linear (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (u : wait m≤76*k) (w : r≤leadCount m k) :
    sample (Double.config x n) (9+15*r) (ray m k)=(r != leadCount m k) := by
  have t := (together p l v u).1.front
  rw [show lane n m k=n+407+ray m k+1 by unfold lane ray cut;omega] at t
  rw [direct,run_eq,steps_add,←run_eq]
  exact forward_sample t w

end Retest

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
