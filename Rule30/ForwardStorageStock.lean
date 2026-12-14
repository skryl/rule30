import Rule30.ForwardStorageHandoff
import Rule30.TwinRelayStream

/-!
An arbitrary sequence of independent pairs can be installed on the
tape. The initial stock depends on their values alone. The preceding
choices that eventually write these records do not enter the encoder.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

abbrev Script := Nat → Pair
def tail (p : Script) : Script := fun j => p (j+1)
def shift (p : Script) (i : Nat) : Script := fun j => p (i+j)
def attach (d : Pair) (x : Tape) := put (raw d) 50 (prepare x)

def part (p : Script) : Nat → Tape
  | 0 => dark
  | k+1 => attach (p 0) (part (tail p) k)

def stream (p : Script) : Tape := fun j => part p (j+1) j
def seed (h : Pair) (p : Script) : Tape := put (input h) 9 (stream p)
def base (i : Nat) := 9+50*i

variable {x y : Tape} {i j n : Nat}

theorem prepare_local (h : ∀ j,j≤i → i≤j+4 → x j=y j) : prepare x i=prepare y i :=
  Loop.back_local _ (fun _ _ _ => Loop.back_local _ (fun k _ _ => h k (by omega) (by omega)))

theorem stable (d : Pair) (h : ∀ k<n,x k=y k) (a : j<n+50) :
    attach d x j=attach d y j := by
  rw [attach,attach,put,put]
  split
  · rfl
  exact prepare_local (fun k _ _ => h k (by omega))

theorem part_stable (p : Script) (n m : Nat) (a : n≤m) (j : Nat) (b : j<50*n) :
    part p m j=part p n j := by
  induction n generalizing p m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [part,part]
      exact stable _ (ih _ _ (by omega)) (by omega)

theorem generated (p : Script) (n j : Nat) (a : j<50*n) :
    stream p j=part p n j := by
  by_cases b : n≤j+1
  · exact part_stable _ _ _ b _ a
  exact (part_stable p (j+1) n (by omega) j (by omega)).symm

theorem expansion (p : Script) : stream p=attach (p 0) (stream (tail p)) := by
  funext j
  rw [generated p (j+2) j (by omega),part]
  exact stable _ (n:=50*(j+1)) (fun i t => (generated _ _ _ t).symm) (by omega)

theorem rest (p : Script) (j : Nat) : stream p (50+j)=prepare (stream (tail p)) j := by
  rw [expansion p,attach,put,if_neg (by omega),Nat.add_sub_cancel_left]

theorem at_zero (p : Script) : shift p 0=p := by funext i;rw [shift,Nat.zero_add]

theorem after (p : Script) (n : Nat) : tail (shift p n)=shift p (n+1) := by
  funext j
  rw [shift,tail,shift,show n+1+j=n+(j+1) by omega]

theorem distance (n : Nat) : base (n+1)=base n+50 := by unfold base;omega

structure Ready (x : Tape) (p : Script) (i : Nat) (s : Bool) : Prop where
  arrive : cursor x (base i)=inlet s
  supplies : Loop.drop x (base i)=stream (shift p i)

theorem initial (h : Pair) (p : Script) : Ready (seed h p) p 0 (first h) := by
  refine ⟨?_,?_⟩
  · exact (segment (seed h p) 0 9 (inlet false) rfl (input h)
      (fun j g => by rw [Nat.zero_add,seed,put,if_pos g])).trans (header h)
  rw [at_zero]
  exact suffix_put (i:=0) (show Loop.drop (seed h p) 0=put (input h) 9 (stream p) by
    funext i;rw [Loop.drop,Nat.zero_add];rfl)

variable {p : Script} {s : Bool}

theorem Ready.packet (a : Ready x p i s) : Packet x (base i) s (p i) (stream (shift p (i+1))) := by
  have z := a.supplies
  rw [expansion,after,attach] at z
  exact ⟨a.arrive,prefix_put z,suffix_put z⟩

theorem Ready.transfer (a : Ready x p i s) :
    Ready (twice x) p (i+1) (select s (toggle s (p i))) := by
  constructor
  · rw [distance];exact a.packet.transfer.1
  rw [distance];exact a.packet.exposed

theorem Ready.substitute (a : Ready x p i s) (e : Pair) :
    Ready (write (twice x) (base i) e) p (i+1) (select s e) := by
  constructor
  · rw [distance];exact (a.packet.route e).1
  rw [distance];exact a.packet.spent e

end Rule30.Twin.Dual.Storage
