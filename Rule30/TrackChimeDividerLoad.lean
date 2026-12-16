import Rule30.TrackChimeDividerAge

/-! The finite prefix uses at most two small dividers per ray.
No flags, times or program answers are precomputed. The prefix
contains only a unary width, a fixed skip and the input bits. -/
namespace Rule30.TrackChime.Divider
open HiddenTile.Ivy.Fifo (Word line cursor)
set_option Elab.async false
set_option maxHeartbeats 400000

def startup (f : Wire) (t : Nat) := f t && decide (76≤tally f t)
def counter (f : Wire) (t : Nat) : Fin 77 := ⟨min 76 (tally f t),by omega⟩

theorem saturates (f : Wire) (t : Nat) :
    (counter f (t+1)).val=min 76 ((counter f t).val+(f t).toNat) := by
  simp only [counter,tally]
  omega

theorem release (f : Wire) (t : Nat) :
    startup f t=(f t && decide ((counter f t).val=76)) := by
  have e : 76≤tally f t ↔ (counter f t).val=76 := by unfold counter;dsimp only;omega
  simp only [startup,e]

theorem warmed {f : Wire} {q : Nat} (h : Train f 0 q) : Train (startup f) (76*q) q := by
  refine ⟨h.1,fun t => ?_⟩
  rw [startup,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,e⟩
    obtain ⟨k,rfl⟩ := (h.2 t).mp p
    rw [h.count] at e
    exact ⟨k-76,by rw [←Nat.add_mul,show 76+(k-76)=k by omega,Nat.zero_add]⟩
  rintro ⟨k,rfl⟩
  rw [←Nat.add_mul,←Nat.zero_add ((76+k)*q)]
  exact ⟨(h.2 _).mpr ⟨_,rfl⟩,by rw [h.count];omega⟩

inductive Part where
  | halve
  | skip
  | data (b : Bool)
  deriving DecidableEq

def applyPart (f : Wire) : Part → Wire
  | .halve => choose f 2 0
  | .skip => startup f
  | .data b => choose f 8 (if b then 3 else 2)

def assemble (parts : List Part) := parts.foldl applyPart (fun _ => true)

theorem every (k : Nat) : Train (assemble (List.replicate k .halve)) 0 (2^k) := by
  induction k with
  | zero =>
    constructor
    · decide
    intro t
    exact ⟨fun _ => ⟨t,by simp⟩,fun _ => rfl⟩
  | succ k ih =>
    have v := ih.filter (show 0<2 by decide)
    rw [Nat.zero_mul,Nat.zero_add,←Nat.pow_succ'] at v
    rw [assemble,List.replicate_succ',List.foldl_append]
    exact v

theorem literal (w : Word) (f : Wire) :
    (w.map Part.data).foldl applyPart f=stages w f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih => rw [List.map_cons,List.foldl_cons,ih,stages];rfl

variable (p : CTS.Program) (w : Word)

def origin := Sieve.base p w 0
def parts := List.replicate (origin p w) Part.halve ++ [.skip] ++ w.map Part.data
def feed : Bus p := ⟨assemble (parts p w),fun _ => cursor p 0⟩

theorem capacity : (parts p w).length≤2*origin p w := by
  simp only [parts,origin,Sieve.base,Sieve.rim,(TrackOrigin.compact p w).2.2,
    List.length_append,List.length_map,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem space : origin p w≤Sieve.duration p w 0 := by
  have f (j : Nat) : j≤(Sieve.field p w).distance j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := Sieve.strict (Sieve.field p w) (Nat.lt_succ_self j)
      exact Nat.lt_of_le_of_lt ih this
  exact Nat.le_trans (Nat.le_add_right _ _) (f (Sieve.index p w 0))

theorem seeded : Matches p w 0 (feed p w) := by
  have f := every (origin p w)
  rw [origin,←Sieve.scale] at f
  have v := chain w (warmed f)
  refine ⟨?_,fun _ _ => rfl⟩
  simp only [Good,stamp,span,Drum.opening,show line p w 0=w from rfl,
    Drum.arrival,Drum.tail,Nat.add_mul,feed,parts,assemble,List.foldl_append,List.foldl_cons,
    List.foldl_nil,literal]
  exact v

end Rule30.TrackChime.Divider
