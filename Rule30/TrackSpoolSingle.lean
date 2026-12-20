import Rule30.TrackSpoolAny

/-! Source classification with at most one exceptional bit. It can
occur anywhere. Once the exceptional zero reaches the next pair
alignment, the following sweep has only zeros and terminates. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false

def ones (n : Nat) := List.replicate n true
def marked (a b : Nat) (v : Bool) := ones a ++ v::ones b

theorem extended (u v : Word) : decoded (u++v)=decoded u++decoded v := List.flatMap_append

theorem pure (n : Nat) : decoded (ones n)=letters n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show ones (n+1)=[true]++ones n from rfl,extended,ih]
    rfl

theorem extend (a b : Nat) (v : Bool) :
    List.replicate a v++List.replicate b v=List.replicate (a+b) v := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

theorem whole (a b : Nat) : marked a b true=ones (a+b+1) := by
  rw [marked,show true::ones b=ones (b+1) from rfl,ones,ones,ones,extend,Nat.add_assoc]

theorem growing (n : Nat) : ¬Halts CTS.next CTS.halted (source (ones (n+1))) := by
  have e : source (ones (n+1))=Choice.input n true := by rw [source,pure];rfl
  rw [e,Choice.halt]
  decide

theorem plain (n : Nat) : machine.walk false false (letters n)=(false,Choice.zeros n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show letters (n+1)=pair++letters n from rfl,Weave.Machine.append,
      show machine.walk false false pair=(false,[false]) from rfl]
    dsimp only
    rw [ih];rfl

theorem flatten (a b : Nat) :
    Weave.Stops machine.compile (false,letters a++Choice.zeros b) := by
  rw [Track.shifted machine _ 1,Weave.Machine.state,Weave.Machine.state,Weave.Machine.turn,
    Weave.Machine.append,plain]
  dsimp only
  have e : machine.walk false false (Choice.zeros b)=
      (decide ((Choice.zeros b).length%2=1),Choice.zeros ((b+1)/2)) := by
    rw [←Choice.discard];exact Track.halve _ _
  rw [e]
  dsimp only
  rw [show Choice.zeros a++Choice.zeros ((b+1)/2)=Choice.zeros (a+(b+1)/2) from
    extend _ _ _]
  exact Choice.drain _ _

theorem loss (a b : Nat) :
    Weave.Stops machine.compile (true,letters a++(false::letters b)) := by
  rw [Track.shifted machine _ 1,Weave.Machine.state,Weave.Machine.state,Weave.Machine.turn,
    Weave.Machine.append,active]
  dsimp only
  rw [show false::letters b=[false]++letters b from rfl,Weave.Machine.append,
    show machine.walk true true [false]=(false,[]) from rfl]
  dsimp only
  rw [Choice.lower,List.nil_append]
  exact flatten _ _

theorem oneDrop (a b : Nat) :
    Weave.Stops machine.compile (true,letters a++([false,false]++letters b)) := by
  rw [Track.shifted machine _ 1,Weave.Machine.state,Weave.Machine.state,Weave.Machine.turn,
    Weave.Machine.append,active]
  dsimp only
  rw [Weave.Machine.append,show machine.walk true true [false,false]=(true,[false]) from rfl]
  dsimp only
  rw [active]
  exact loss _ _

theorem single (a b : Nat) (v : Bool) :
    Halts CTS.next CTS.halted (source (marked a b v)) ↔ v=false := by
  cases v
  · refine ⟨fun _ => rfl,fun _ => ?_⟩
    rw [source,marked,extended,pure,show false::ones b=[false]++ones b from rfl,extended,pure]
    exact oneDrop _ _
  rw [whole]
  exact ⟨fun h => False.elim (growing _ h),fun h => by contradiction⟩

theorem double (n : Nat) : twins (ones n)=ones (n*2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show twins (ones (n+1))=true::true::twins (ones n) from rfl,ih,Nat.succ_mul]
    rfl

theorem twinsDrop (a b : Nat) :
    twins (marked a b false)=ones (a*2)++([false,false]++ones (b*2)) := by
  rw [marked,twins,List.flatMap_append,List.flatMap_cons,←twins,←twins,double,double]

theorem pairedHalt (a b : Nat) (v : Bool) :
    Halts CTS.next CTS.halted (source (twins (marked a b v))) ↔ v=false := by
  cases v
  · refine ⟨fun _ => rfl,fun _ => ?_⟩
    rw [source,twinsDrop,extended,pure,extended,pure]
    change Weave.Stops machine.compile
      (true,letters (a*2)++([false,false,false,false]++letters (b*2)))
    rw [Track.shifted machine _ 1,Weave.Machine.state,Weave.Machine.state,Weave.Machine.turn,
      Weave.Machine.append,active]
    dsimp only
    rw [Weave.Machine.append,
      show machine.walk true true [false,false,false,false]=(true,[false,false]) from rfl]
    dsimp only
    rw [active]
    exact oneDrop _ _
  rw [whole,double,show (a+b+1)*2=((a+b)*2+1)+1 by omega]
  exact ⟨fun h => False.elim (growing _ h),fun h => by contradiction⟩

end Rule30.TrackSpool.Lanes
