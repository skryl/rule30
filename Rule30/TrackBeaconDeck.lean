import Rule30.TrackBeaconBanks
import Rule30.TrackBeaconCopies
import Rule30.DoubleRelayBobbinScriptSource

/-! The fixed Script compiler encodes X and Y by equal-width tokens.
Only two token counts change when the source counters are swapped.
The unmodified script and separator stay between the same banks. -/
namespace Rule30.TrackBeacon.Residue.Deck
open DoubleRelay.Bobbin
open Script.Deck
open Track (Sym)
set_option Elab.async false

abbrev Letter := Cell Script.PC

def token (a : Script.Axis) : Letter := .plain .seek (.reg (some a))
def wrap (x : Sym Letter) : Word :=
  Weave.input (Script.alphabet.block Script.machine Script.payload x)
def cell (x : Letter) := wrap (.cell false x)
def X := cell (token .X)
def Y := cell (token .Y)
def lead := wrap (.cell true (token .X))

theorem equal : X.length=Y.length := by
  rw [X,Y,cell,cell,wrap,wrap,Weave.length,Weave.length,Track.Alphabet.block_length,
    Track.Alphabet.block_length]
  have e (b : Nat) : Track.width Script.machine b (.cell false (token .X))=
      Track.width Script.machine b (.cell false (token .Y)) := by simp [Track.width,Script.machine,controller,token,action,flag,select,Script.program,hit,mode]
  rw [e]

theorem length : 0<X.length := by
  rw [X,cell,wrap,Weave.length,Track.Alphabet.block_length]
  have h : 0<Script.payload.length := Script.alphabet.program_pos _
  exact Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le h (Nat.le_add_right ..))

def side {m : Nat} (p : Script.Table m) (i : Fin m) (b : Bool) :=
  (digits .Z i.val++slots b (Track.Script.encode (Script.tape p))).map (Cell.plain Script.PC.seek)

def strand (x y : Nat) (v : List Letter) : List Letter :=
  List.replicate (2^x) (token .X) ++ List.replicate (2^y) (token .Y) ++ v

def middle {m : Nat} (p : Script.Table m) (i : Fin m) :=
  Y++(side p i false).flatMap cell++cell (.seam .seek)++X

def tail {m : Nat} (p : Script.Table m) (i : Fin m) :=
  Y++(side p i true).flatMap cell++wrap .last

variable {m : Nat} (p : Script.Table m) (i : Fin m)

theorem cells (x y : Nat) :
    Script.cells p ⟨i,x,y⟩=strand x y (side p i false) ++
      .seam .seek :: strand x y (side p i true) := by
  simp only [Script.cells,Script.initial,input,load,bank,digits,List.map_append,List.map_replicate,
    strand,side,token,List.append_assoc]

theorem encode (s : Script.State m) :
    Script.input p s=
      (Track.mark true (Script.cells p s)++[Sym.last]).flatMap wrap := by
  rw [Script.input,Script.word,Track.Alphabet.input,Track.Alphabet.raw,Track.Alphabet.tape,
    Weave.input,List.flatMap_assoc]
  rfl

theorem shape (x y : Nat) :
    Script.input p ⟨i,x,y⟩=banks X Y lead (middle p i) (tail p i) x y := by
  have x' : List.replicate (2^x) (token .X)=token .X::List.replicate (2^x-1) (token .X) := by
    rw [←List.replicate_succ,Nat.sub_add_cancel (Nat.two_pow_pos _)]
  have y' : List.replicate (2^y) (token .Y)=List.replicate (2^y-1) (token .Y)++[token .Y] := by
    rw [←List.replicate_succ',Nat.sub_add_cancel (Nat.two_pow_pos _)]
  rw [encode,cells]
  simp only [strand,x',y',List.cons_append,Track.mark,List.map_append,List.map_cons,List.map_nil,
    List.map_replicate,List.flatMap_append,List.flatMap_cons,List.flatMap_replicate,
    List.flatMap_nil,List.append_nil,List.nil_append,List.append_assoc,banks,blocks,middle,tail,
    copies,lead,X,Y,cell,List.flatMap_map]
  rfl

theorem approaches (s : Script.State m) : Track.Approaches Script.payload (Script.word p s) :=
  Script.alphabet.approaches Script.machine (nonempty Script.program)
    (Script.Deck.present (Script.initial p s)) (Script.Deck.correct Script.program (Script.initial p s)).1

theorem notice (s : Script.State m) (a : Stage) :
    a.Notice clock (board clock Script.payload (Script.word p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (a.notice clock (approaches p s) (Script.alphabet.program_pos _)).trans (Script.fixed p s)

end Rule30.TrackBeacon.Residue.Deck
