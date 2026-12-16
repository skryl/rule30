import Rule30.ForwardLoomRetryRecover

/-! A diagnostic can delete the first high at any selection of
open drain contacts that actually carry 0110. Every other site and
every intervening update is left alone. The unedited system needs
neither a fault schedule nor a delivery observer. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly.Home.Nine

def Faults (d : Nat) (p e : Gate) := ∀k,e k=true → p k=true ∧ op d k=.drain
def available (p e : Gate) : Gate := fun k => p k && !e k

instance (x : Row) : Decidable (packet x) := by unfold packet;infer_instance

def erase (x : Row) (b : Bool) := if b=true ∧ packet x then clear x else x
def prior (x : Row) (e : Gate) : Nat → Row
  | 0 => x
  | k+1 => run (erase (prior x e k) (e k)) stride
def sentRow (x : Row) (e : Gate) (k : Nat) := erase (prior x e k) (e k)
def trial (x : Row) (e : Gate) (t : Nat) :=
  run (sentRow x e (t/stride)) (t%stride)

variable {x y : Row} {p e : Gate} {k d t : Nat} {i j : Mode}

theorem slot (x : Row) (e : Gate) (k : Nat) (l : t<stride) :
    trial x e (stride*k+t)=run (sentRow x e k) t := by
  rw [trial,show (stride*k+t)/stride=k by unfold stride at *;omega,
    show (stride*k+t)%stride=t by unfold stride at *;omega]

theorem atSlot (x : Row) (e : Gate) (k : Nat) : trial x e (stride*k)=sentRow x e k :=
  slot (t:=0) x e k (by decide)

theorem clean (x : Row) (t : Nat) : trial x (fun _ => false) t=run x t := by
  have h (k : Nat) : prior x (fun _ => false) k=run x (stride*k) := by
    induction k with
    | zero => rw [prior,Nat.mul_zero];rfl
    | succ k ih => rw [prior,erase,if_neg (by simp),ih,←run_add,Nat.mul_succ]
  rw [trial,sentRow,erase,if_neg (by simp),h,←run_add,Nat.div_add_mod]

theorem Loaded.recurrent (g : Loaded x d p i) (a : Faults d p e) (k : Nat) :
    Aligned (prior x e k) (plan d p) (7*k) (code (track d i k)) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [prior,erase,track]
    split
    · rename_i h
      have b := (signal ih).mp h.2
      rw [b] at ih ⊢
      have u := a k h.1
      rw [u.2]
      exact rearmed ih u.1 u.2
    exact stroke ih

theorem Loaded.attempts (g : Loaded x d p i) (a : Faults d p e) (k : Nat) :
    packet (prior x e k) ↔ packet (run x (stride*k)) := by
  rw [signal (g.recurrent a k),signal (g.after k)]

theorem edit (x : Row) (b : Bool) :
    (∀j,j≠5 → erase x b j=x j) ∧
    (erase x b 5≠x 5 ↔ b=true ∧ packet x) := by
  unfold erase
  split
  · rename_i v
    exact ⟨fun j q => if_neg q,iff_of_true (by rw [v.2.2.1,show clear x 5=false by rfl];decide) v⟩
  rename_i h
  exact ⟨fun _ _ => rfl,iff_of_false (by simp) h⟩

theorem Loaded.cut (g : Loaded x d p i) (a : Faults d p e) (k : Nat) :
    (∀j,j≠5 → trial x e (stride*k) j=prior x e k j) ∧
    (trial x e (stride*k) 5≠prior x e k 5 ↔ e k=true ∧ packet (run x (stride*k))) := by
  rw [atSlot,←g.attempts a k]
  exact edit _ _

theorem Loaded.trace (g : Loaded x d p i) (a : Faults d p e)
    (h : Loaded y d p j) (w : Live j) (k : Nat) (l : t<stride) :
    trial x e (stride*k+t) sensor=
      if e k=true then run y (stride*k+t) sensor else run x (stride*k+t) sensor := by
  have q := g.recurrent a k
  rw [slot x e k l,sentRow,erase]
  split
  · rename_i c
    rw [if_pos c.1,run_add]
    rw [(signal q).mp c.2] at q
    exact mutedLevel q (a k c.1).1 (h.after k) (Bobbin.live w _ _).ne l
  rename_i c
  rw [Seven.commonTrace q (g.after k),←run_add]
  split
  · rename_i b
    apply Decidable.byContradiction
    intro z
    obtain ⟨r,u,_,v⟩ := (g.loss h w _).mp z
    have eq : r=k := by unfold stride at u l;omega
    subst r
    exact c ⟨b,(g.attempts a k).mpr ((g.sends k).mpr v)⟩
  rfl

end Rule30.ForwardLoom.Retry
