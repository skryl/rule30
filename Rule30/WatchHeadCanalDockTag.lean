import Rule30.WatchHeadCanalDockResult

/-! A 23-site test identifies the incoming tap. It takes no
counter, phase, input length, clock or initial row. Reading
the adjacent site zero supplies the actual data bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
open Plan.Packed (pack pack_bit)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)

def label (z : Nat) := if z=747 then 4 else if z=951019 then 10 else if z=5030635 then 16 else 0
def number (x : Row) := Plan.Packed.pack (fun i => x (1+↑i)) 23
def read (x : Row) := label (number x)
def sample (x : Row) := if read x=0 then none else some (read x,!x 0)
def due (d : Nat) := if d=0 then 4 else if d=432 then 10 else if d=28080 then 16 else 0

theorem positive {x : Row} (h : read x≠0) : number x%2^11=747 := by
  unfold read label at h
  split at h
  · rename_i e;rw [e]
  split at h
  · rename_i e;rw [e]
  split at h
  · rename_i e;rw [e]
  contradiction

theorem needed {x : Row} (h : read x≠0) : x 10=true := by
  have p := congrArg (fun z => Nat.testBit z 9) (positive h)
  dsimp only at p
  rw [number,Nat.testBit_mod_two_pow,pack_bit] at p
  exact p.trans (by decide +kernel)

theorem same {x y : Row} (h : ∀ i>0, x i=y i) : read x=read y := by
  rw [read,read,number,number]
  have e : (fun i : Nat => x (1+↑i))=fun i : Nat => y (1+↑i) :=
    funext fun i => h _ (by omega)
  rw [e]

theorem top {x : Row} {z : Nat} (h : Fast.Top x 1 z) :
    read x=label (z%2^23) := by
  rw [read,number]
  apply congrArg label
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack_bit,Nat.testBit_mod_two_pow,h]

def scan (g : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,r,z => (label ((z>>>(k+r+1))%2^23)==due (g-(k+r))) && scan g k r (Ray.hop z)

theorem scanned {g k r z : Nat} (a : scan g k r z=true) (i : Nat) (hi : i<k) :
    label ((Ray.walk z i >>> (k+r-i))%2^23)=due (g-(k+r-i-1)) := by
  induction k generalizing z i with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true,beq_iff_eq] at a
    cases i with
    | zero =>
      rw [Ray.walk,Nat.sub_zero,Nat.succ_add,show (k+r).succ-1=k+r by omega]
      exact a.1
    | succ i =>
      have e (u n : Nat) : Ray.walk u (n+1)=Ray.walk (Ray.hop u) n := by
        induction n with
        | zero => rfl
        | succ n h => exact congrArg Ray.hop h
      rw [e,show k+1+r-(i+1)=k+r-i by omega]
      exact ih a.2 _ (by omega)

theorem join {g k r z p q : Nat} (a : scan g k (r+p) z=true) (e : Ray.walk z k=q)
    (b : scan g r p q=true) : scan g (k+r) p z=true := by
  induction k generalizing z with
  | zero => rw [Nat.zero_add,show z=q from e,b]
  | succ k ih =>
    have f (u n : Nat) : Ray.walk u (n+1)=Ray.walk (Ray.hop u) n := by
      induction n with
      | zero => rfl
      | succ n h => exact congrArg Ray.hop h
    rw [f] at e
    rw [scan,Bool.and_eq_true,←Nat.add_assoc k] at a
    rw [Nat.succ_add,scan,Bool.and_eq_true]
    exact ⟨a.1,ih a.2 e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
