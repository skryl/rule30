import Rule30.TrackSpoolParity

/-! A closed mixed family beyond the first parity change. The left
block comprises 2^d copies of 0b and the right block 2^d copies of 01.
For b=false the singleton before the right block changes which half
is selected. Every subsequent pass, including the first empty tape,
has a closed expression. -/
namespace Rule30.TrackSpool.Line
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def source (d : Nat) (b : Bool) := Depth.source d [b,true]
def stop (d : Nat) := 3*d+5

/-- Layout parameters depend only on input width and turn number. -/
def scale (d k : Nat) := if k≤d+1 then Depth.live d k else Depth.live (d+1) k
def reserve (d k : Nat) :=
  if k≤d+1 then Depth.cold d k else if k<stop d then 2^(3*d+3-k) else 0
def stock (d k : Nat) := if k≤d+1 then Depth.live d k else 0
def fixed (d k : Nat) := decide (k≤d+1 ∨ k=3*d+4)
def phase (d k : Nat) (b : Bool) := if fixed d k then true else b
def data (d k : Nat) (b : Bool) :=
  (if b then letters (scale d k) else Choice.zeros (reserve d k)) ++ letters (stock d k)
def state (d k : Nat) (b : Bool) : Weave.State := (phase d k b,data d k b)

theorem origin (d : Nat) (b : Bool) :
    Depth.word d 0 [b,true]=many [false,b] (2^d)++letters (2^d) := by
  rw [Depth.word,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Depth.inputWord,Depth.inputWord];rfl

theorem extend (n m : Nat) : letters n++letters m=letters (n+m) := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [show letters (n+1)=pair++letters n from rfl,List.append_assoc,ih,Nat.succ_add]
    rfl

theorem live (d k : Nat) : state d k true=(true,letters (Depth.live (d+1) k)) := by
  simp only [state,phase,ite_self,data,↓reduceIte,extend,scale,stock]
  split
  · rw [Depth.live,Depth.live,show d+1+k=d+k+1 by omega,Nat.pow_succ];congr 2;omega
  rw [Nat.add_zero]

theorem first (d k : Nat) (l : k≤d+1) (b : Bool) :
    state d k b=(true,Depth.word d k [b,true]) := by
  have e : fixed d k=true := decide_eq_true (Or.inl l)
  simp only [state,phase,e,data,scale,stock,reserve,Depth.word,Depth.piece,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,l,↓reduceIte]

theorem late (d k : Nat) (l : d+1<k) :
    state d k false=(decide (k=3*d+4),Choice.zeros (if k<stop d then 2^(3*d+3-k) else 0)) := by
  simp only [state,phase,fixed,data,reserve,stock,Nat.not_le_of_lt l,false_or,
    Bool.false_eq_true,↓reduceIte,letters,many,List.append_nil]
  cases decide (k=3*d+4) <;> rfl

theorem collapse (d : Nat) :
    machine.turn (state d (d+1) false)=state d (d+2) false := by
  rw [first d _ (Nat.le_refl _),late d _ (by omega)]
  simp only [Depth.word,List.flatMap_cons,List.flatMap_nil,List.append_nil,Depth.piece,
    Depth.coldLast,Bool.false_eq_true,↓reduceIte]
  change machine.walk true true ([false] ++ letters (Depth.live d (d+1)))=_
  rw [Weave.Machine.append,show machine.walk true true [false]=(false,[]) from rfl]
  dsimp only
  rw [Choice.lower,decide_eq_false (by omega),if_pos (by unfold stop;omega),
    show 3*d+3-(d+2)=d+(d+1) by omega];rfl

theorem drain (d k : Nat) (l : d+1<k) :
    machine.turn (state d k false)=state d (k+1) false := by
  rw [late _ _ l,late _ _ (by omega)]
  unfold stop
  rcases show k<3*d+3 ∨ k=3*d+3 ∨ k=3*d+4 ∨ 3*d+4<k by omega with h|rfl|rfl|h
  · rw [if_pos (by omega),if_pos (by omega),decide_eq_false (by omega),
      decide_eq_false (by omega),machine,Track.halve,Choice.discard,Choice.zeros,
      List.length_replicate,show 3*d+3-k=3*d+3-(k+1)+1 by omega,Nat.pow_succ,
      decide_eq_false (by omega),show (2^(3*d+3-(k+1))*2+1)/2=2^(3*d+3-(k+1)) by omega]
  · rw [if_pos (by omega),if_pos (by omega),decide_eq_false (by omega),
      decide_eq_true (by omega),Nat.sub_self,Nat.sub_eq_zero_of_le (by omega)]
    rfl
  · rw [if_pos (by omega),if_neg (by omega),decide_eq_true (by omega),
      decide_eq_false (by omega),Nat.sub_eq_zero_of_le (by omega)]
    rfl
  rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega),decide_eq_false (by omega)]
  rfl

theorem advance (d k : Nat) (b : Bool) :
    machine.turn (state d k b)=state d (k+1) b := by
  cases b
  · rcases show k≤d ∨ k=d+1 ∨ d+1<k by omega with h|rfl|h
    · rw [first _ _ (by omega),first _ _ (by omega)]
      exact Depth.walk _ _ h _
    · exact collapse _
    exact drain _ _ h
  rw [live,live,Depth.twice]
  exact active _

theorem turns (d k : Nat) (b : Bool) :
    machine.state (true,Depth.word d 0 [b,true]) k=state d k b := by
  induction k with
  | zero => rw [first _ _ (by omega)];rfl
  | succ k ih => rw [Weave.Machine.state,ih,advance]

theorem epoch (d k : Nat) (b : Bool) :
    Code.epoch (source d b) (2*k)=Weave.start table (state d k b) := by
  induction k with
  | zero => rw [first _ _ (by omega)];rfl
  | succ k ih =>
    rw [Nat.mul_succ,Code.epoch,Code.epoch,ih,Weave.first,Weave.second]
    change Weave.start table (Weave.turn machine.compile (state d k b))=_
    rw [Weave.Machine.exactly,advance]

end Rule30.TrackSpool.Line
