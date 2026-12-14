import Rule30.CompassPilotTable

/-!
A reachability tree and a family of distinguishing continuations.
The certificates prove a lower bound for deterministic one-pass
automata on the original tape alphabet with an end-of-input decision.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)

def access : Nat := 0x86847e7a74706b6a696864605e5c5a58565452504e4d4c4b4a464341403f3e3b3938373632312f2e2c2a28262422201e1d1b1a19181715141311100c0a080705040302010000
def suffixes : Nat := 0x86847e7c7a766f6d6a68666462605c5a57565554504e4c4a46444341403f3d3c3b3a39383432302d2a2928262522201e1d1c1b1a19181413100f0e0b0a090805040302010000
def signature : Nat := 0xdfffffffffffbfffffffffffffffffdfff77fffffffffdfffffffffffffffffefffffefffffff7ffffffffdfffffffffffffffbfffdfffffffffffefffffffffffeffffffffdfffffffffdfffffff7ffdfffffffffff7ffffffffffffffdfffdfffffffffffdfffffeffffeffffffffffdfffffffffffffff7ffffffffffefffffffff7ffffffff7fffffffbffffffffffff7fffdfffffffeffffffffeffffffffffffffbffffffffffffffbfffffeffffbffffffffffdffffffffffefffffffdffefffffffffffdffffffffffffffbffffffffffdffffffffffdffffffdfffffffffdfffffffffff7ffffffbffffdffffffffff7ffffffffffffdffffffffffffffdfffffffdffbfffffffffffdfffffffffbffffffffeffffffffffefffffffbffefffffffffffdfffffefffffffffff7feffffffffff7ffffffffffffff7fffffffeffffffffffffffefffffffffdfffffffffbfdfffffffffffbffffffffdffffffffffbfffffffff7ffffffffbfefffffffffffeffffffffffffbfffffffdfffffeffffffffff7f7ffffffffffedfff7ffff7ffffffffffbffff7ffffffffffdffffffffbffffffffff7fbffffffffffefffffffffffbfffffffffdffff7ffffffffffdff7fffffffffdbfffffbfdfffffffffffdffffbffffffffffefffffffffffdfffffffbf7ffffffffffbffffffbf7fffffff7fffbffdfff7ffffbfffdfdfd7ffffffffffdff7ffeffffeffedffffffde7ffffffefffbdfffe6ffffffffffffffffffffffffffeffbffffdffeffd7fffffffdf5fffffdfffddfffff7cef9dfbfffffdbf5753fffbffbffbffffdeebbfbffdf7fdfefb783fbfe7bf7ffffebe50

def link (c : Nat) (i : Key) := key (field 8 c i/2)
def label (c : Nat) (i : Key) := (field 8 c i).testBit 0
def response (i j : Key) := (field 70 signature i).testBit j.val

theorem path (i : Key) (h : i≠0) :
    (link access i).val<i.val ∧ transition (link access i) (label access i)=i := by
  decide +revert +kernel

theorem reachable (i : Key) : ∃ u : Word, u.foldl transition 0=i := by
  by_cases a : i=0
  · exact ⟨[],a.symm⟩
  obtain ⟨u,p⟩ := reachable (link access i)
  exact ⟨u++[label access i],by rw [List.foldl_append,p,List.foldl_cons,List.foldl_nil,
    (path i a).2]⟩
termination_by i.val
decreasing_by exact (path _ a).1

theorem baseResponse (i : Key) : response i 0=flag i := by decide +revert +kernel

theorem previous (j : Key) (h : j≠0) : (link suffixes j).val<j.val := by
  decide +revert +kernel

set_option maxHeartbeats 6000000 in
theorem action (i j : Key) (h : j≠0) :
    response i j=response (transition i (label suffixes j)) (link suffixes j) := by
  decide +revert +kernel

theorem words (j : Key) :
    ∃ v : Word, ∀ i : Key, flag (v.foldl transition i)=response i j := by
  by_cases h : j=0
  · subst j
    exact ⟨[],fun i => (baseResponse _).symm⟩
  obtain ⟨v,g⟩ := words (link suffixes j)
  exact ⟨label suffixes j::v,fun i => by rw [List.foldl_cons,g,action _ j h]⟩
termination_by j.val
decreasing_by exact previous _ h

set_option maxHeartbeats 4000000 in
theorem different (i j : Key) (e : field 70 signature i=field 70 signature j) :
    i=j := by decide +revert +kernel

theorem separates {i j : Key}
    (e : ∀ v : Word, flag (v.foldl transition i)=flag (v.foldl transition j)) : i=j := by
  apply different
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases a : k<70
  · let t : Key := ⟨k,a⟩
    obtain ⟨v,g⟩ := words t
    exact (g i).symm.trans ((e v).trans (g j))
  have z (i : Key) : (field 70 signature i).testBit k=false := by
    rw [field,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
    simp [a]
  rw [z,z]

theorem minimal {S : Type} (initial : S) (step : S → Bool → S) (done : S → Bool)
    (h : ∀ w : Word, done (w.foldl step initial)=true ↔ marked w) :
    ∃ f : Key → S, ∀ i j, f i=f j → i=j := by
  let w := fun i => Classical.choose (reachable i)
  have got (i : Key) : (w i).foldl transition 0=i := Classical.choose_spec (reachable i)
  refine ⟨fun i => (w i).foldl step initial,?_⟩
  intro i j a
  apply separates
  intro v
  have eq (i : Key) :
      flag (v.foldl transition i)=done (v.foldl step ((w i).foldl step initial)) := by
    have b := (correct (w i++v)).trans (h _).symm
    rw [List.foldl_append,List.foldl_append,got] at b
    exact Bool.eq_iff_iff.mpr b
  rw [eq,eq]
  exact congrArg (fun x => done (v.foldl step x)) a

end Rule30.Rotor.Front.Pair.Compass.Pilot
