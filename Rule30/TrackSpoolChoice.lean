import Rule30.TrackSpoolSource

/-! Turning the first pair from 01 to 00 at any size. The first
substitution then emits a single zero in place of 0101. All the
remaining pairs have the wrong alignment for reproduction on their
next visit. The formal source program uses no extra control word. -/
namespace Rule30.TrackSpool.Choice
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def opening (b : Bool) : Word := [false,b]
def data (n : Nat) (b : Bool) := opening b ++ letters n
def input (n : Nat) (b : Bool) := Weave.start table (true,data n b)
def headY (b : Bool) := Weave.middle ((opening b).flatMap (table.write true))
def tapeY (n : Nat) (b : Bool) := headY b ++ many (block true) n
def child (b : Bool) : Word := if b then payload else [false]
def result (n : Nat) (b : Bool) := child b ++ letters (n*2)
def tapeX (n : Nat) (b : Bool) := Weave.input (result n b)
def zeros (n : Nat) := List.replicate n false

theorem middle (n : Nat) (b : Bool) :
    Code.pass (input n b)=
      (⟨Weave.slot true,tapeY n b⟩ : CTS.Config (Weave.program table)) := by
  have h : Weave.middle ((letters n).flatMap (table.write true))=many (block true) n := by
    have u := tape n true
    rw [if_pos rfl,prepared,Weave.first] at u
    exact congrArg CTS.Config.tape u
  rw [input,Weave.first]
  change (⟨Weave.slot true,Weave.middle ((opening b ++ letters n).flatMap (table.write true))⟩ :
    CTS.Config (Weave.program table))=_
  rw [List.flatMap_append,Weave.middle,List.flatMap_append,←Weave.middle,←Weave.middle,h]
  rfl

theorem next (n : Nat) (b : Bool) :
    machine.turn (true,data n b)=(true,result n b) := by
  change machine.walk true true (opening b++letters n)=_
  rw [Weave.Machine.append,show machine.walk true true (opening b)=(true,child b) by cases b <;> rfl]
  dsimp only
  rw [active];rfl

theorem second (n : Nat) (b : Bool) :
    Code.pass (Code.pass (input n b))=
      (⟨Weave.slot true,tapeX n b⟩ : CTS.Config (Weave.program table)) := by
  rw [input,Weave.first,Weave.second]
  change Weave.start _ (Weave.turn machine.compile (true,data n b))=_
  rw [Weave.Machine.exactly,next]
  rfl

theorem length (n : Nat) (b : Bool) :
    (tapeY n b).length=(if b then 48 else 24)+48*n ∧
    (tapeX n b).length=(if b then 32 else 8)+32*n := by
  rw [tapeY,List.length_append,width,lengths.2.1,tapeX,Weave.length,
    result,List.length_append,letters,width,show pair.length=2 from rfl]
  have u : (headY b).length=(if b then 48 else 24) := by cases b <;> rfl
  rw [u]
  cases b <;> simp [child,payload,pair] <;> omega

theorem lower (n : Nat) :
    machine.walk true false (letters n)=(false,zeros n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show letters (n+1)=pair++letters n from rfl,Weave.Machine.append,
      show machine.walk true false pair=(false,[false]) from rfl]
    dsimp only
    rw [ih,zeros,zeros,List.replicate_succ];rfl

theorem shifted (n : Nat) :
    machine.turn (true,result n false)=(false,zeros (n*2)) := by
  change machine.walk true true ([false]++letters (n*2))=_
  rw [Weave.Machine.append,show machine.walk true true [false]=(false,[]) from rfl]
  dsimp only
  rw [lower];rfl

theorem discard (n : Nat) : Track.thin (zeros n)=zeros ((n+1)/2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      rw [show zeros (n+2)=false::false::zeros n from rfl,Track.thin,ih n (by omega),
        show (n+2+1)/2=(n+1)/2+1 by omega]
      rfl

theorem produce (n : Nat) :
    (zeros n).flatMap (Track.emit payload)=zeros n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show zeros (n+1)=false::zeros n from rfl,List.flatMap_cons,ih]
    rfl

theorem drain (n : Nat) (b : Bool) :
    Weave.Stops machine.compile (b,zeros n) := by
  induction n using Nat.strongRecOn generalizing b with
  | ind n ih =>
    match n with
    | 0 => rw [Weave.Machine.terminal];exact ⟨0,rfl⟩
    | 1 => rw [Weave.Machine.terminal];exact ⟨2,by cases b <;> rfl⟩
    | n+2 =>
      rw [Track.shifted machine _ 1,Weave.Machine.state,Weave.Machine.state]
      cases b
      · rw [machine,Track.halve,discard]
        exact ih _ (by omega) _
      rw [machine,Track.substitute,show (zeros (n+2)).tail=zeros (n+1) from rfl,discard,produce]
      exact ih _ (by omega) _

theorem halt (n : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (input n b) ↔ b=false := by
  change Weave.Stops machine.compile (true,data n b) ↔ _
  cases b
  · rw [Track.shifted machine _ 2,Weave.Machine.state,Weave.Machine.state,Weave.Machine.state,
      next,shifted]
    exact ⟨fun _ => rfl,fun _ => drain _ _⟩
  rw [Weave.Machine.terminal]
  have h (k : Nat) : machine.state (true,data n true) k=(true,letters ((n+1)*2^k)) := by
    induction k with
    | zero => rw [Nat.pow_zero,Nat.mul_one];rfl
    | succ k ih =>
      rw [Weave.Machine.state,ih,Nat.pow_succ,←Nat.mul_assoc]
      exact active _
  constructor
  · rintro ⟨k,e⟩
    rw [h] at e
    have f : (letters ((n+1)*2^k)).length=0 := by rw [show letters _=[] from e];rfl
    rw [letters,width,show pair.length=2 from rfl] at f
    have a : 0<(n+1)*2^k := Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos k)
    omega
  intro bad;contradiction

end Rule30.TrackSpool.Choice
