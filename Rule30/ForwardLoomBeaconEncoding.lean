import Rule30.ForwardLoomBeaconLoop

/-! Finite versions start on the same periodic wall and end
in blank space. An extra empty job is the terminator. -/
namespace Rule30.ForwardLoom.Beacon
open Source (tape writes)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal.Compare (base)
open Watched.Control.Seven.Edge.Sound.Port (West)

def decode : Word → List Job
  | a::_::c::w => (if a then some true else if c then some false else none)::decode w
  | _ => []

def schedule (xs : List Job) : Stream := fun n => xs[n]?.getD (some false)
def span (xs : List Job) := (cut (xs.length+1)).toNat

def code : Encoding where
  left := Canal.wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i : Fin (span (decode w)) => row (schedule (decode w)) (1+↑i.val)

def load (xs : List Job) := code.row (tape xs)

theorem decoded (xs : List Job) : decode (tape xs)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [show tape (a::xs)=triple a++tape xs by simp [tape],triple,
      List.cons_append,List.cons_append,List.cons_append,List.nil_append,decode,ih]
    cases a with
    | none => rfl
    | some v => cases v <;> rfl

theorem encoded (xs : List Job) :
    West (row (schedule xs)) (load xs) (cut (xs.length+1)) := by
  intro i l
  rw [load,Encoding.row]
  dsimp only [code]
  simp only [decoded,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  by_cases h : i<1
  · rw [if_pos h,Canal.wall_read,row,if_pos (by change i≤533;omega)]
    have q := Canal.Compare.intact 0 (1-i-1).toNat
    rwa [show Canal.Compare.origin 0-↑(1-i-1).toNat=i by unfold Canal.Compare.origin;omega] at q
  rw [if_neg h,dif_pos (by unfold span;omega)]
  congr 1
  omega

variable {xs : List Job} {w : Word} {n : Nat} {v : Bool}

theorem present (l : n≤xs.length) : Entry (load xs) n (schedule xs n) := by
  intro i a b
  rw [←encoded xs i (Int.le_trans b (monotone (by omega)))]
  exact entry _ _ _ a b

theorem admission (h : writes xs=v::w) :
    ∃ n<xs.length, schedule xs n=some v ∧ ∀j<n,schedule xs j=none := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases a with
    | none =>
      have f : writes xs=v::w := by simpa [writes] using h
      obtain ⟨n,l,r,s⟩ := ih f
      refine ⟨n+1,by simp [l],r,?_⟩
      intro j u
      cases j
      · rfl
      exact s _ (by omega)
    | some c =>
      simp [writes] at h
      exact ⟨0,by simp,by rw [←h.1];rfl,by intro _ l;omega⟩

theorem selects (h : writes xs=v::w) :
    ∃n<xs.length,Preset (load xs) n v ∧ ∀j<n,Entry (load xs) j none := by
  obtain ⟨i,l,e,r⟩ := admission h
  have u := present (xs:=xs) (Nat.le_of_lt l)
  rw [e] at u
  refine ⟨i,l,⟨West.trans (past r) ((encoded xs).trim (monotone (by omega))),u⟩,?_⟩
  intro j q
  rw [←r j q]
  exact present (by omega)

end Rule30.ForwardLoom.Beacon
