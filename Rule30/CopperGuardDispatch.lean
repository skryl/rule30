import Rule30.CopperGuardChase
import Rule30.CopperGuardLedger

/-!
At a genuine packet launch, fetch the fourth rule in the slot
from the moving header. Zero displacement keeps the scout a
short distance ahead. Every nonzero displacement lets the two
cursors meet at the new launch by forward motion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open CTS (Program)
open Queue (launch body)
open Queue.Echo (Trace Launch)

def Commit (L : Trace) (B s r t u : Nat) :=
  if B=0 then t=s ∧ u=r else Chase L B s r t ∧ u=t

def payload (size d : Nat) (L : Trace) (s i : Nat) (b : Bool) :=
  if b then 2*Queue.read (4*size) d (L s) (3*(4*i+3)) else 0

def Dispatch (size d : Nat) (L : Trace) (s r i : Nat) (b : Bool) (t u : Nat) :=
  ∃ y z, Read L s r (some b) y z ∧ Commit L (payload size d L s i b) y z t u

variable {L : Trace} {s r t z i j u v d B n : Nat} {p : Program} {w : Word} {b c : Bool}

theorem Commit.unique (h : Commit L B s r t u) (g : Commit L B s r z v) :
    t=z ∧ u=v := by
  unfold Commit at h g
  split at h <;> rename_i f <;> simp [f] at g
  · omega
  have := h.1.unique g.1;omega

theorem Dispatch.unique (h : Dispatch n d L s r i b t u)
    (g : Dispatch n d L s r i c z v) : b=c ∧ t=z ∧ u=v := by
  obtain ⟨_,_,f,h⟩ := h
  obtain ⟨_,_,k,g⟩ := g
  obtain ⟨a,rfl,rfl⟩ := f.unique k
  obtain rfl := Option.some.inj a
  exact ⟨rfl,h.unique g⟩

theorem Dispatch.forward (h : Dispatch n d L s r i b t u) (a : s≤r) :
    s≤t ∧ r≤u ∧ t≤u := by
  obtain ⟨_,_,f,k⟩ := h
  have x := f.forward a
  unfold Commit at k
  split at k
  · omega
  have := k.1.forward x.2.1;omega

theorem magnitude (v : Word) (g : v=flag ∨ ∃ w, v=encode w) :
    v=[] ∨ 2444≤body v := by
  rcases g with rfl|⟨u,rfl⟩
  · exact .inr (by decide)
  rcases u with _|⟨b,u⟩
  · exact .inl rfl
  right
  cases b <;> simp [first,body,Bool.toNat] <;> omega

theorem commit (h : Launch p L s j (encode w)) (g : Near s r j)
    (v : Word) (a : v=flag ∨ ∃ w, v=encode w) :
    ∃ t u, Commit L (body v) s r t u ∧ Near t u j ∧
      Launch p L t j (encode w++v) := by
  rcases magnitude v a with rfl|f
  · rw [List.append_nil]
    exact ⟨s,r,⟨rfl,rfl⟩,g,h⟩
  obtain ⟨t,d,l⟩ := installed h g v f
  refine ⟨t,t,?_,⟨Nat.le_refl _,by have := Nat.two_pow_pos j;omega⟩,l⟩
  rw [Commit,if_neg (by omega)]
  exact ⟨d,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
