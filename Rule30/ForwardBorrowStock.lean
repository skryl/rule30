import Rule30.ForwardBorrowHandoff

/-!
A stream of arbitrary pairs. Four scans free the next packet and
all its successors. The encoder does not consult the selectors.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script select)

def attach (d : Pair) (x : Tape) := put pre 22 (put (raw d) 54 (prepare x))

def part (p : Script) : Nat → Tape
  | 0 => dark
  | k+1 => attach (p 0) (part (Storage.tail p) k)

def stream (p : Script) : Tape := fun j => part p (j+1) j
def seed (h : Pair) (p : Script) : Tape := put (head h) 4 (stream p)
def base (i : Nat) := 4+76*i
def port (i : Nat) := base i+22

variable {x y : Tape} {i j n : Nat}

theorem prepare_local (h : ∀ j,j≤i → i≤j+8 → x j=y j) : prepare x i=prepare y i :=
  Loop.back_local _ (fun _ _ _ => Loop.back_local _ (fun _ _ _ =>
    Loop.back_local _ (fun _ _ _ => Loop.back_local _ (fun k _ _ => h k (by omega) (by omega)))))

theorem stable (d : Pair) (h : ∀ k<n,x k=y k) (a : j<n+76) :
    attach d x j=attach d y j := by
  simp only [attach,put]
  split
  · rfl
  split
  · rfl
  exact prepare_local (fun k _ _ => h k (by omega))

theorem part_stable (p : Script) (n m : Nat) (a : n≤m) (j : Nat) (b : j<76*n) :
    part p m j=part p n j := by
  induction n generalizing p m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [part,part]
      exact stable _ (ih _ _ (by omega)) (by omega)

theorem generated (p : Script) (n j : Nat) (a : j<76*n) :
    stream p j=part p n j := by
  by_cases b : n≤j+1
  · exact part_stable _ _ _ b _ a
  exact (part_stable p (j+1) n (by omega) j (by omega)).symm

theorem expansion (p : Script) : stream p=attach (p 0) (stream (Storage.tail p)) := by
  funext j
  rw [generated p (j+2) j (by omega),part]
  exact stable _ (n:=76*(j+1)) (fun i t => (generated _ _ _ t).symm) (by omega)

theorem rest (p : Script) (j : Nat) : stream p (76+j)=prepare (stream (Storage.tail p)) j := by
  rw [expansion p,attach,put,if_neg (by omega),put,if_neg (by omega),
    show 76+j-22-54=j by omega]

theorem distance (i : Nat) : base (i+1)=port i+54 := by unfold port base;omega

structure Ready (x : Tape) (p : Script) (i : Nat) (s : Bool) : Prop where
  arrive : ∃ z,track x (base i)=root s z
  supplies : Loop.drop x (base i)=stream (Storage.shift p i)

theorem initial (h : Pair) (p : Script) : Ready (seed h p) p 0 (first h) := by
  refine ⟨⟨true,?_⟩,?_⟩
  · exact (Loop.movement (seed h p) (head h) 0 4 empty rfl
      (fun j g => by rw [Nat.zero_add,seed,put,if_pos g])).trans (header h)
  rw [Storage.at_zero]
  exact suffix_put (i:=0) (show Loop.drop (seed h p) 0=put (head h) 4 (stream p) by
    funext i;rw [Loop.drop,Nat.zero_add];rfl)

variable {p : Script} {s : Bool}

theorem Ready.packet (a : Ready x p i s) :
    Packet x (port i) s (p i) (stream (Storage.shift p (i+1))) := by
  obtain ⟨z,r⟩ := a.arrive
  have w := a.supplies
  rw [expansion,Storage.after,attach] at w
  have b := boundary x _ s z r (prefix_put w)
  exact ⟨by unfold port;omega,b.1,b.2,prefix_put (suffix_put w),suffix_put (suffix_put w)⟩

theorem Ready.transfer (a : Ready x p i s) :
    Ready (passes x 4) p (i+1) (select s (p i)) := by
  constructor <;> rw [distance]
  · exact a.packet.transfer.2.1
  exact a.packet.transfer.2.2

theorem Ready.substitute (a : Ready x p i s) (e : Pair) :
    Ready (scan (write (passes x 3) (port i) e)) p (i+1) (select s e) := by
  constructor <;> rw [distance]
  · exact (a.packet.route e).2.1
  exact (a.packet.route e).2.2

def stage (x : Tape) (i : Nat) := passes x (4*i)

theorem next (x : Tape) (n : Nat) : stage x (n+1)=passes (stage x n) 4 := by
  rw [stage,Nat.mul_succ,passes_add];rfl

def route (p : Script) (i : Nat) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => select (route p i s k) (p (i+k))

def address (h : Pair) (p : Script) (i : Nat) := route p 0 (first h) i

theorem Ready.advance (a : Ready x p i s) (k : Nat) :
    Ready (stage x k) p (i+k) (route p i s k) := by
  induction k with
  | zero => exact a
  | succ k ih => rw [next,← Nat.add_assoc,route];exact ih.transfer

variable (h : Pair) (p : Script) (i : Nat)

theorem active : Ready (stage (seed h p) i) p i (address h p i) := by
  have a := (initial h p).advance i
  rw [Nat.zero_add] at a
  exact a

theorem decision : address h p (i+1)=select (address h p i) (p i) := by
  rw [address,route,Nat.zero_add];rfl

def test (h : Pair) (p : Script) (i : Nat) (e : Pair) :=
  write (passes (stage (seed h p) i) 3) (port i) e

theorem resume (e : Pair) :
    Ready (scan (test h p i e)) p (i+1) (select (address h p i) e) :=
  (active h p i).substitute e

theorem route_test (e : Pair) : Output (passes (test h p i e) 3) (port i) (address h p i) e :=
  ((active h p i).packet.route e).1

theorem ordinary : test h p i (p i)=passes (stage (seed h p) i) 3 := by
  have a := (active h p i).packet.sample.2.2.2.1
  exact (congrArg (write _ (port i)) a.symm).trans (unchanged _ _)

end Rule30.Twin.Dual.Borrow
