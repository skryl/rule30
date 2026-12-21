import Rule30.ComplexityBinaryCode

/-!
Embed thirteen-way address tables into four binary digits. New
addresses always emit an identity octet, even if a later valid
digit denotes a constant action. Hence the ordering of the
original product, including noncommuting factors, is preserved.
-/
namespace Rule30.Complexity.Packed.Binary
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Op act exec)
open Balanced.Op
open Actions (Cell)
open Positive (Pin Plan load)
open Rotor.Cap (detector)
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200
set_option Elab.async false
variable {α : Type} {b : Bool} {m : Nat}

variable {σ : Type}
def fill (n : Nat) (s : List σ) : List (Option σ) :=
  s.map some ++ List.replicate (n-s.length) none

def output (f : σ → Op) : Option σ → Op
  | none => idle
  | some x => f x

theorem filled (s : List σ) {n : Nat} (l : s.length≤n) : (fill n s).length=n := by
  rw [fill,List.length_append,List.length_map,List.length_replicate];omega

theorem keep (f : σ → Op) (s : List σ) (n : Nat) :
    erase ((fill n s).map (output f))=erase (s.map f) := by
  have a (r : Nat) : erase ((List.replicate r (none : Option σ)).map (output f))=[] := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ,List.map_cons,erase,List.filter_cons,output,if_neg (by simp)]
      exact ih
  rw [fill,List.map_append,List.map_map,erase,List.filter_append,←erase,←erase,a,List.append_nil]
  rfl

theorem uniform (s : List σ) (f : σ → List α) (k : Nat) (u : ∀i,(f i).length=k) :
    (s.flatMap f).length=s.length*k := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.flatMap_cons,List.length_append,u,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem silent (r : Nat) (f : Option σ → List Op) (e : erase (f none)=[]) :
    erase ((List.replicate r none).flatMap f)=[] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,List.flatMap_cons,erase,List.filter_append,←erase,←erase,e,ih];rfl

theorem chunks (s : List σ) (f g : σ → List Op) (e : ∀x,erase (f x)=erase (g x)) :
    erase (s.flatMap f)=erase (s.flatMap g) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.flatMap_cons,erase,List.filter_append] at *
    rw [e,ih]

theorem chunksMap (s : List σ) (f : σ → List Op) (g : Option σ → List Op)
    (h : erase (g none)=[]) (e : ∀x,erase (g (some x))=erase (f x)) (n : Nat) :
    erase ((fill n s).flatMap g)=erase (s.flatMap f) := by
  rw [fill,List.flatMap_append,List.flatMap_map,erase,List.filter_append,←erase,←erase,
    silent _ _ h,List.append_nil]
  exact chunks s (fun x=>g (some x)) f e

theorem zeros (n : Nat) : erase (List.replicate n idle)=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,erase,List.filter_cons,if_neg (by simp)]
    exact ih

end Rule30.Complexity.Packed.Binary
