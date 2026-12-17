import Rule30.TrackGraftBranch

/-! The source starts at phase four. Even letters are independent.
Each group has a common odd letter. For the first d+1 turns every
group starts the return pass in the same phase. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

structure Group (d : Nat) where
  free : Fin (2^d) → Bool
  bit : Bool

variable {d : Nat}

def Group.heads (g : Group d) : Word := List.ofFn g.free
def Group.pairs (g : Group d) : Data := g.heads.map fun a => (a,g.bit)
def data (w : List (Group d)) := w.flatMap Group.pairs
def unpack (v : Data) := v.flatMap fun p => [p.1,p.2]
def tandem (u : Word) (b : Bool) := u.flatMap fun a => [a,b]
def copies (n : Nat) (u : Word) := (List.replicate n u).flatten
def Group.frame (g : Group d) : Nat → Word
  | 0 => tandem g.heads g.bit
  | k+1 => if g.bit then copies (2^d) payload else List.replicate (2^(d-k)) false
def stream (w : List (Group d)) (k : Nat) := w.flatMap fun g => g.frame k
def input (v : Data) := Weave.start table (true,unpack v)

theorem Group.count (g : Group d) : g.pairs.length=2^d := by
  simp only [Group.pairs,Group.heads,List.length_map,List.length_ofFn]

theorem count (w : List (Group d)) : (data w).length=2^d*w.length := by
  induction w with
  | nil => simp [data]
  | cons g w ih =>
    rw [show data (g::w)=g.pairs++data w from rfl,List.length_append,Group.count,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem first (w : List (Group d)) : stream w 0=unpack (data w) := by
  simp only [stream,unpack,data,List.flatMap_assoc]
  apply congrArg (fun f : Group d → Word => w.flatMap f)
  funext g
  rw [Group.frame,Group.pairs,List.flatMap_map]
  rfl

theorem tandem_walk (u : Word) (b : Bool) :
    machine.walk true true (tandem u b)=(true,copies u.length (Track.emit payload b)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h : machine.walk true true (tandem (a::u) b)=
      let p := machine.walk true true (tandem u b)
      (p.1,Track.emit payload b++p.2) := rfl
    rw [h,ih,List.length_cons,copies,copies,List.replicate_succ,List.flatten_cons]

theorem regenerate (n : Nat) :
    machine.walk true true (copies n payload)=(true,copies n payload) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show copies (n+1) payload=payload++copies n payload from rfl,Weave.Machine.append,
      show machine.walk true true payload=(true,payload) from rfl]
    dsimp only
    rw [ih]

theorem contract (n : Nat) :
    machine.walk true true (List.replicate (2*n) false)=(true,List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show List.replicate (2*n+2) false=
       [false,false]++List.replicate (2*n) false from rfl,Weave.Machine.append,
      show machine.walk true true [false,false]=(true,[false]) from rfl]
    dsimp only
    rw [ih,List.replicate_succ];rfl

theorem one (g : Group d) (k : Nat) (l : k≤d) :
    machine.walk true true (g.frame k)=(true,g.frame (k+1)) := by
  cases k with
  | zero =>
    rw [Group.frame,tandem_walk,Group.frame,show g.heads.length=2^d by simp [Group.heads],Nat.sub_zero]
    cases g.bit
    · have s (n : Nat) : copies n [false]=List.replicate n false := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [show copies (n+1) [false]=false::copies n [false] from rfl,ih,List.replicate_succ]
      exact congrArg (Prod.mk true) (s _)
    rfl
  | succ k =>
    rw [Group.frame,Group.frame]
    cases g.bit
    · rw [if_neg (by decide),if_neg (by decide),
        show 2^(d-k)=2*2^(d-(k+1)) by rw [←Nat.pow_succ',show (d-(k+1)).succ=d-k by omega]]
      exact contract _
    exact regenerate _

theorem whole (w : List (Group d)) (k : Nat) (l : k≤d) :
    machine.turn (true,stream w k)=(true,stream w (k+1)) := by
  change machine.walk true true (stream w k)=_
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [show stream (g::w) k=g.frame k++stream w k from rfl,Weave.Machine.append,one g k l]
    dsimp only
    rw [ih]
    rfl

theorem reached (w : List (Group d)) (k : Nat) (l : k≤d+1) :
    Code.epoch (input (data w)) (2*k)=Weave.start table (true,stream w k) := by
  unfold input table
  rw [Weave.at_round,Weave.Machine.simulated]
  have h : machine.state (true,unpack (data w)) k=(true,stream w k) := by
    induction k with
    | zero => rw [first];rfl
    | succ k ih => rw [Weave.Machine.state,ih (by omega),whole w k (by omega)]
  rw [h]

theorem epoch (w : List (Group d)) (k : Nat) (y : Bool) (l : k≤d+1) :
    (Code.epoch (input (data w)) (2*k+y.toNat)).tape=(stream w k).flatMap (code y) := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,reached w k l];rfl
  rw [Bool.toNat_true,Code.epoch,reached w k l,Weave.first]
  change Weave.middle ((stream w k).flatMap (table.write true))=_
  simp only [Weave.middle,List.flatMap_assoc]
  rfl

end Rule30.TrackGraft
