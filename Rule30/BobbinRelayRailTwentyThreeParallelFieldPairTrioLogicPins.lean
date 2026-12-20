import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One distinct unsigned site per literal occurrence, in right-to-left order.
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

def occurrences : List (Inst α) → Nat → List (Nat × α)
  | [],_ => []
  | none::ls,n => occurrences ls (n+186)
  | some l::ls,n => (n+17,l.key)::occurrences ls (n+144)

def pins (_outer : Bool) (f : Formula α) : List (Int × α) :=
  (occurrences (code f) 72).map (fun (i,key) => ((↑(offset f) : Int)-↑i,key))

theorem keysOf (ls : List (Inst α)) (n : Nat) :
    (occurrences ls n).map Prod.snd=ls.filterMap (fun l => l.map Lit.key) := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih => cases l <;> simp [occurrences,ih]

theorem keys (outer : Bool) (f : Formula α) :
    (pins outer f).map Prod.snd=f.flatten.map Lit.key := by
  rw [pins,List.map_map]
  change (occurrences (code f) 72).map Prod.snd=_
  rw [keysOf]
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp [code,List.filterMap_map,Function.comp_def,ih]

theorem bounds {ls : List (Inst α)} {key : α} (h : (i,key)∈occurrences ls n)
    (outer : Bool) (a : α → Bool) : n≤i ∧ i<n+span (material outer a ls) := by
  induction ls generalizing n with
  | nil => simp [occurrences] at h
  | cons l ls ih =>
    rw [material,combined]
    cases l with
    | none =>
      rw [emit,sizeClose]
      rw [occurrences] at h
      have := ih h
      omega
    | some l =>
      rw [emit,sizeGate]
      rw [occurrences,List.mem_cons] at h
      rcases h with h|h
      · have : i=n+17 := congrArg Prod.fst h
        omega
      have := ih h
      omega

theorem ordered (ls : List (Inst α)) (n : Nat) :
    (occurrences ls n).Pairwise (fun a b => a.1<b.1) := by
  induction ls generalizing n with
  | nil => exact .nil
  | cons l ls ih =>
    cases l with
    | none => exact ih _
    | some l =>
      rw [occurrences,List.pairwise_cons]
      refine ⟨?_,ih _⟩
      rintro ⟨i,key⟩ h
      have := (bounds h false (fun _ => false)).1
      change n+17<i
      omega

theorem unique (outer : Bool) (f : Formula α) :
    (pins outer f).Pairwise (fun a b => a.1>b.1) := by
  rw [pins,List.pairwise_map]
  apply (ordered _ _).imp
  intro x y h
  change (↑(offset f) : Int)-↑x.1>↑(offset f)-↑y.1
  omega

theorem look (ls : List (Inst α)) (n i : Nat) (key : α) :
    lookup ls n i=some key ↔ (i,key)∈occurrences ls n := by
  induction ls generalizing n with
  | nil => simp [lookup,occurrences]
  | cons l ls ih =>
    cases l with
    | none => exact ih _
    | some l =>
      rw [lookup,occurrences,List.mem_cons]
      split
      next h =>
        have o : (i,key) ∉ occurrences ls (n+144) := by
          intro m
          have := (bounds m false (fun _ => false)).1
          omega
        rw [or_iff_left o]
        simp [h,eq_comm]
      next h => simp [ih,h]

theorem wire_iff (outer : Bool) (f : Formula α) (z : Int) (key : α) :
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

theorem placed (outer : Bool) (f : Formula α) (a : α → Bool) (z : Int) (key : α)
    (h : (z,key)∈pins outer f) : seed outer f a z=a key := by
  simpa only [(wire_iff outer f z key).mpr h] using wire outer f a a z

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
