import Rule30.BobbinLogicTailPrimeEpoch

/-!
The longer pulse histories encode both the quotient and the low digit
without collisions. Each terminal starts with an existing marker and
departs from the idle pulse at a certified trit. No choice of the
unknown continuation can make two distinct input counts agree.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

variable {x s : Tape} {n i j k : Nat} {a b c : Trace} {α : Type} {f : α → Trace} {u v : α}

theorem divide (h : Future x n (a++b)) :
    Future x n a ∧ Future (steps x a.length) n b := by
  rw [←List.reverse_reverse a] at h
  obtain ⟨p,q⟩ := Live.split h
  rw [List.length_reverse] at q
  rw [At,List.length_reverse] at p
  exact ⟨p,q⟩

theorem more (a : Trace) (i k : Nat) (u : Trace) :
    line a (i+k) u = line a i (line a k u) := (Crystal.film_more _ _ _ _).symm

theorem succ (a : Trace) (i : Nat) (u : Trace) :
    line a (i+1) u=a++line a i u := by
  rw [Nat.add_comm,more,line]
  simp only [Crystal.film,Twin.train,List.append_nil,List.reverse_reverse]

theorem release (h : Future x n (line a i b)) :
    Future (steps x (a.length*i)) n b := by
  obtain ⟨_,m⟩ := Live.split h
  rwa [Twin.train_len,List.length_reverse,List.length_nil,Nat.add_zero] at m

/-- Two finite chronological prefixes may be compared without assuming either
one is longer. -/
def agrees : Trace → Trace → Bool
  | u::a,v::b => u == v && agrees a b
  | _,_ => true

theorem compatible (h : Future x n a) (q : Future x n b) : agrees a b=true := by
  induction a generalizing x b with
  | nil => rfl
  | cons u a ih =>
    cases b with
    | nil => rfl
    | cons v b =>
      obtain ⟨p,r⟩ := future_cons.mp h
      obtain ⟨s,t⟩ := future_cons.mp q
      rw [agrees,←p,←s,ih r t]
      simp

def Codes (a : Trace) (f : α → Trace) :=
  ∀ u, agrees a (f u)=false ∧ ∀ v, agrees (f u) (f v)=true → u=v

theorem unique (e : Codes a f) (h : Future x n (line a i (f u)))
    (q : Future x n (line a j (f v))) : i=j ∧ u=v := by
  induction i generalizing x j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,(e u).2 v (compatible h q)⟩
    | succ j =>
      rw [succ] at q
      have z := compatible (divide q).1 (show Future x n (f u) from h)
      rw [(e u).1] at z
      contradiction
  | succ i ih =>
    rw [succ] at h
    cases j with
    | zero =>
      have z := compatible (divide h).1 (show Future x n (f v) from q)
      rw [(e v).1] at z
      contradiction
    | succ j =>
      rw [succ] at q
      obtain ⟨a,b⟩ := ih (divide h).2 (divide q).2
      exact ⟨congrArg Nat.succ a,b⟩

namespace Half
def output (b : Bool) := if b then pattern 3 else register false

theorem codes : Codes clock tail := by unfold Codes; decide +kernel

theorem emits {b : Bool} (h : Future x n (line clock i (tail b))) :
    Mark (steps x (24*i)) n (output b) := by
  have h' : Future (steps x (24*i)) n (tail b) := release h
  cases b
  · exact ⟨h'⟩
  · exact ⟨(divide (a:=pattern 3) (b:=digits "12012122") h').1⟩

end Half

namespace Quarter
theorem codes : Codes clock tail := by unfold Codes; decide +kernel

theorem emits {r : Fin 4} (h : Future x n (line clock i (tail r))) :
    Mark (steps x (48*i)) n (register (decide (r≠0))) := by
  have h' : Future (steps x (48*i)) n (tail r) := release h
  let a := register (decide (r≠0))
  have p : tail r=a++(tail r).drop a.length := by
    clear h h'
    unfold a
    revert r
    decide +kernel
  rw [p] at h'
  exact ⟨(divide h').1⟩

end Quarter
end Field.Pair.Prime.Epoch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
