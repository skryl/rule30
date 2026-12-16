import Rule30.QueueVetoConvoyLegal

/-! At each trial the queue faces the same position in a genuine
packet. The next generated ordinary data symbol changes the outcome.
The expressions for the clocks use only these finite word formulas. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192

def replies := batch 0 (copies rawHigh 6)
def payload (n j : Nat) := (copies rawHigh (width n-12*j)++rawLow)++copies replies (2*j)
def batchAt (n j : Nat) := second n+96*j
def index (n j : Nat) := batchAt n j+2
def message (b : Bool) (n j : Nat) := if b then steady n else payload n j
def template (b : Bool) (n j : Nat) := (after (block (message b n j)) 2).tape
def control (b : Bool) (n j : Nat) := b || decide (j≤n)

theorem plates (b : Bool) (n j : Nat) (l : j≤n+1) :
    current b n (batchAt n j)=block (message b n j) := by
  cases b
  · have m : 6*(2*j)+(width n-12*j)=width n := by unfold width;omega
    have h : train n=copies (copies rawHigh 6) (2*j)++
        (copies rawHigh (width n-12*j)++rawLow) := by
      rw [←copies_mul,←List.append_assoc,←copies_add,m];rfl
    rw [batchAt,append,positive,h,show 96*j=48*(2*j) by omega,sweep _ _ (by rfl)]
    rfl
  rw [batchAt,show 96*j=48*(2*j) by omega,eternal]
  rfl

theorem head (n j : Nat) (l : j≤n+1) :
    ∃ u, payload n j=none::some (decide (j≤n))::u := by
  by_cases g : j≤n
  · obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero
      (show width n-12*j≠0 by unfold width;omega)
    rw [payload,e,copies,decide_eq_true g]
    exact ⟨_,rfl⟩
  rw [payload,show width n-12*j=0 by unfold width;omega,copies,decide_eq_false g]
  exact ⟨_,rfl⟩

theorem genuine (n j : Nat) (l : j≤n+1) :
    ∃ u, (current false n (batchAt n j)).tape=
      Siren.flag++Siren.letter (some (decide (j≤n)))++Siren.render u := by
  obtain ⟨u,e⟩ := head n j l
  refine ⟨u,?_⟩
  rw [plates _ _ _ l,message,if_neg (by decide),e];rfl

theorem template_eq (b : Bool) (n j : Nat) (l : j≤n+1) :
    (current b n (index n j)).tape=template b n j := by
  rw [index,append,plates _ _ _ l];rfl

theorem senses (b : Bool) (n j : Nat) (l : j≤n+1) :
    ∃ u, template b n j=(!b)::false::control b n j::u := by
  cases b
  · obtain ⟨u,e⟩ := head n j l
    rw [template,message,if_neg (by decide),e,block,Siren.duplicate]
    exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem uniform (b : Bool) (n j : Nat) (l : j≤n+1) :
    ∃ u, (current b n (index n j)).tape=(!b)::false::control b n j::u := by
  rw [template_eq _ _ _ l]
  exact senses _ _ _ l

end Rule30.QueueVeto.Convoy
