import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicDeepWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The ordered pin vector for all three levels.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Deep

def occurrences : List (Op α) → Nat → List (Nat × α)
  | [],_ => []
  | .endGroup::ls,n => occurrences ls (n+186)
  | .endTerm::ls,n => occurrences ls (n+104)
  | .input l::ls,n => (n+59,l.key)::occurrences ls (n+290)

def pins (_outer : Bool) (f : Circuit α) : List (Int × α) :=
  (occurrences (code f) 86).map (fun (i,key) => ((↑(offset f) : Int)-↑i,key))

def pinKey : Op α → Option α
  | .input l => some l.key
  | _ => none

theorem chunkKeys (g : Formula α) :
    (chunk g).filterMap pinKey=g.flatten.map Lit.key := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    have h : (pinKey ∘ Op.input)=(fun l : Lit α => some l.key) := rfl
    simp [chunk,List.filterMap_map,h,pinKey,ih]

theorem keysOf (ls : List (Op α)) (n : Nat) :
    (occurrences ls n).map Prod.snd=ls.filterMap pinKey := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih => cases l <;> simp [occurrences,pinKey,ih]

theorem keys (outer : Bool) (f : Circuit α) :
    (pins outer f).map Prod.snd=f.flatten.flatten.map Lit.key := by
  rw [pins,List.map_map]
  change (occurrences (code f) 86).map Prod.snd=_
  rw [keysOf]
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp [code,List.flatten_append,chunkKeys,pinKey,ih]

theorem bounds {ls : List (Op α)} {key : α} (h : (i,key)∈occurrences ls n)
    (outer : Bool) (a : α → Bool) : n≤i ∧ i<n+span (build outer a ls) := by
  induction ls generalizing n with
  | nil => simp [occurrences] at h
  | cons l ls ih =>
    rw [build,combined]
    cases l with
    | endGroup =>
      rw [encode,sizeReset]
      rw [occurrences] at h
      have := ih h
      omega
    | endTerm =>
      rw [encode,sizeStop]
      rw [occurrences] at h
      have := ih h
      omega
    | input l =>
      rw [encode,sizeGate]
      rw [occurrences,List.mem_cons] at h
      rcases h with h|h
      · have : i=n+59 := congrArg Prod.fst h
        omega
      have := ih h
      omega

theorem ordered (ls : List (Op α)) (n : Nat) :
    (occurrences ls n).Pairwise (fun a b => a.1<b.1) := by
  induction ls generalizing n with
  | nil => exact .nil
  | cons l ls ih =>
    cases l with
    | endTerm => exact ih _
    | endGroup => exact ih _
    | input l =>
      rw [occurrences,List.pairwise_cons]
      refine ⟨?_,ih _⟩
      rintro ⟨i,key⟩ h
      have := (bounds h false (fun _ => false)).1
      change n+59<i
      omega

theorem unique (outer : Bool) (f : Circuit α) :
    (pins outer f).Pairwise (fun a b => a.1>b.1) := by
  rw [pins,List.pairwise_map]
  apply (ordered _ _).imp
  intro x y h
  change (↑(offset f) : Int)-↑x.1>↑(offset f)-↑y.1
  omega

theorem look (ls : List (Op α)) (n i : Nat) (key : α) :
    lookup ls n i=some key ↔ (i,key)∈occurrences ls n := by
  induction ls generalizing n with
  | nil => simp [lookup,occurrences]
  | cons l ls ih =>
    cases l with
    | endTerm => exact ih _
    | endGroup => exact ih _
    | input l =>
      rw [lookup,occurrences,List.mem_cons]
      split
      next h =>
        have o : (i,key) ∉ occurrences ls (n+290) := by
          intro m
          have := (bounds m false (fun _ => false)).1
          omega
        rw [or_iff_left o]
        simp [h,eq_comm]
      next h => simp [ih,h]

theorem wire_iff (outer : Bool) (f : Circuit α) (z : Int) (key : α) :
    wiring outer f z=some key ↔ (z,key)∈pins outer f := by
  have e := placement outer f
  rw [pins,List.mem_map,wiring]
  constructor
  · split
    next l =>
      rw [look]
      exact fun h => ⟨(_,key),h,Prod.ext (by dsimp;omega) rfl⟩
    simp
  rintro ⟨⟨i,k⟩,m,h⟩
  have b := (bounds m outer (fun _ => false)).2
  rw [total] at b
  have a : ↑(offset f)-↑i=z := congrArg Prod.fst h
  have t : k=key := congrArg Prod.snd h
  unfold port at e
  rw [if_pos (by omega),look,show (↑(offset f)-z).toNat=i by omega,←t]
  exact m

theorem placed (outer : Bool) (f : Circuit α) (a : α → Bool) (z : Int) (key : α)
    (h : (z,key)∈pins outer f) : seed outer f a z=a key := by
  simpa only [(wire_iff outer f z key).mpr h] using wire outer f a a z

end Deep

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
