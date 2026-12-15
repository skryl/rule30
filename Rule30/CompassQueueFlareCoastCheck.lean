import Rule30.CompassQueueFlareCoastRules

/-! Proof checker for a table of forbidden words. Children
must refer to strictly earlier rows. Each node is independent
of all the unrecorded cells of the orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
open Watched.Control.Motion.Vault.Ray (hop)

def raw (data k : Nat) := (data>>>(192*k))%2^192

def unpack (z : Nat) : Entry :=
  ⟨z%256,(z>>>8)%32,(z>>>13)%32,(z>>>18)%32,(z>>>23)%2^24⟩

def entry (data k : Nat) := unpack (raw data k)
def child (z b : Nat) := (z>>>(49+11*b))%2048
def old (z : Nat) (b : Fin 4) := (z>>>(93+24*b.val))%2^24 + 2^(unpack z).width*b.val

def useAt (data k b i w u v x : Nat) : Bool :=
  let j := child (raw data k) b
  decide (j<k) && (entry data j).fits i w u v x

def checked (M : Plate) (data k : Nat) : Bool :=
  let a := raw data k
  let q := entry data k
  match (a>>>47)%4 with
  | 0 => q.width==2 && q.before==0 && q.after==1 && !(possible M q.phase q.bits)
  | 1 => decide (∀ b : Fin 2, useAt data k b.val q.phase (q.width+1)
      q.before q.after (q.bits+2^q.width*b.val)=true)
  | 2 => decide (0<q.after) && decide (∀ b : Fin 4, useAt data k b.val
      (M.future q.phase) q.width (q.before+1) (q.after-1)
      (hop (q.bits+2^q.width*b.val)%2^q.width)=true)
  | _ => decide (0<q.before) && decide (∀ b : Fin 4,
      old a b>>>q.width=b.val ∧ hop (old a b)%2^q.width=q.bits ∧
      useAt data k b.val (M.past q.phase) (q.width+2) (q.before-1)
        (q.after+1) (old a b)=true)

def verified (M : Plate) (data : Nat) : Nat → Bool
  | 0 => true
  | k+1 => checked M data k && verified M data k

theorem sound {M : Plate} {data k : Nat} (e : checked M data k=true)
    (a : ∀ j<k,(entry data j).ok M) : (entry data k).ok M := by
  have link {b i w u v x : Nat} (h : useAt data k b i w u v x=true) : Bad M i w u v x := by
    dsimp only [useAt] at h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    exact Entry.apply (a _ h.1) h.2
  dsimp only [checked] at e
  unfold Entry.ok
  split at e
  · simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true] at e
    rw [e.1.1.1,e.1.1.2,e.1.2]
    exact guard ((show ∀ z : Bool, (!z)=true → z=false by decide) _ e.2)
  · rw [decide_eq_true_eq] at e
    exact split fun b => link (e b)
  · rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at e
    exact next e.1 fun b => link (e.2 b)
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at e
  exact prev e.1 (old (raw data k)) fun b =>
    ⟨(e.2 b).1,(e.2 b).2.1,link (e.2 b).2.2⟩

theorem all {M : Plate} {data n : Nat} (h : verified M data n=true) : ∀ j<n,(entry data j).ok M := by
  induction n with
  | zero => intro j l;omega
  | succ n ih =>
    rw [verified,Bool.and_eq_true] at h
    intro j a
    by_cases c : j=n
    · rw [c]
      exact sound h.1 (ih h.2)
    exact ih h.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
