import Rule30.PacketTargetOrbit

/-!
A change to the written site can persist through arbitrarily many
more stored-target stages, then through all future boundaries on
the fixed alternating command. Targets in the suffix are arbitrary.
-/
namespace Rule30.Diagonal.Packets

def Enabled (xs : Records) := ∀ p ∈ xs, p.1=true

theorem fold_not {xs : Records} (h : Enabled xs) (x : Bool) :
    fold xs (!x) = !fold xs x := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨a,b⟩
    have f : a=true := h (a,b) (by simp)
    have g : Enabled xs := fun p hp => h _ (by simp [hp])
    rw [fold,fold,f,show result (!x) true b = !result x true b by cases x <;> cases b <;> rfl]
    exact ih g _

variable {v v' : Scans} {r : Row} {s n k : Nat} {x b d : Bool} {xs : Records}

theorem Continues.geometric (h : Continues v s n x xs alternate) (pos : 0<k) :
    Boundary (v (s+89*xs.length+84*k))
      (front (n+241*xs.length+228*k) (track alternate (fold xs x) k)) := by
  have c := h.forever k
  refine (c.last ?_ (alternate_cycle k)).boundary
  cases k with
  | zero => omega
  | succ k =>
    have e := (h.forever k).shape
    rw [Nat.mul_succ,Nat.mul_succ,track,← Nat.add_assoc,← Nat.add_assoc]
    rw [Nat.add_assoc s, h.future] at e
    rw [show s+89*xs.length+84*k+84=s+(89*xs.length+84*k+84) by omega,
      h.future,Sweep.powers_add]
    exact e

theorem Continues.apart (a : Continues v s n x xs alternate)
    (b : Continues v' s n (!x) xs alternate) (h : Enabled xs) (pos : 0<k) :
    ∃ i j, Boundary (v (s+89*xs.length+84*k)) i ∧
      Boundary (v' (s+89*xs.length+84*k)) j ∧ (i+4=j ∨ j+4=i) := by
  refine ⟨_,_,a.geometric pos,b.geometric pos,?_⟩
  rw [fold_not h,different]
  cases track alternate (fold xs x) k <;> simp [front] <;> omega

theorem Stage.persistent (g : Blank r) (h : Stage (pairAt r s) n x b d (queue alternate xs))
    (f : Enabled xs) (pos : 0<k) :
    let m := n+228
    let a := s+84
    let z := !(result x b d)
    let v := Sweep.branch r a m ((raised x b d).1,z)
    let t := s+89+89*xs.length+84*k
    Sweep.plant r a m ((raised x b d).1,z) = Forward.put (run r (a+m)) (↑a-↑m) z ∧
    ∃ i j, Boundary (pairAt r t) i ∧ Boundary (v t) j ∧ (i+4=j ∨ j+4=i) := by
  have e := Stage.after g h (!(result x b d))
  exact ⟨e.1,(Stage.send g h).apart e.2 f pos⟩

end Rule30.Diagonal.Packets
