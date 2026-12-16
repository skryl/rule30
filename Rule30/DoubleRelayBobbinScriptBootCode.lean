import Rule30.DoubleRelayBobbinScriptBootRun
import Rule30.DoubleRelayBobbinScriptSource

/-! A fixed 39-label script machine and one fixed eight-appendant cyclic-tag source. The initial X, Y and Z registers are all zero. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Boot

set_option Elab.async false

def code : Label → Fin 39
  | .run q => ⟨(Script.code q).val,Nat.lt_trans (Script.code q).isLt (by decide)⟩
  | .test false => 18
  | .test true => 19
  | .digit false => 20
  | .digit true => 21
  | .shift false => 22
  | .shift true => 23
  | .push false => 24
  | .push true => 25
  | .extra false => 26
  | .extra true => 27
  | .drain false => 28
  | .drain true => 29
  | .add false => 30
  | .add true => 31
  | .address => 32
  | .build => 33
  | .skip false => 34
  | .skip true => 35
  | .discard false => 36
  | .discard true => 37
  | .ignore => 38

def label (i : Fin 39) : Label :=
  if h : i.val<18 then .run (Script.label ⟨i.val,h⟩)
  else match i.val with
  | 18 => .test false
  | 19 => .test true
  | 20 => .digit false
  | 21 => .digit true
  | 22 => .shift false
  | 23 => .shift true
  | 24 => .push false
  | 25 => .push true
  | 26 => .extra false
  | 27 => .extra true
  | 28 => .drain false
  | 29 => .drain true
  | 30 => .add false
  | 31 => .add true
  | 32 => .address
  | 33 => .build
  | 34 => .skip false
  | 35 => .skip true
  | 36 => .discard false
  | 37 => .discard true
  | _ => .ignore

theorem inverse (q : Label) : label (code q)=q := by
  cases q <;> first | rfl | (rename_i d;cases d <;> rfl)

def alphabet := Deck.symbols code label inverse
def machine := Deck.controller program
def payload := alphabet.program machine
def source : CTS.Program := Track.Shape.table payload
def encoding := Rotor.Front.Pair.Compass.Queue.code source
def report := Weave.QueueRun.report (Track.machine payload)

theorem letters : alphabet.n=1053 := rfl

theorem base : alphabet.B=8192 := by
  rw [Track.Alphabet.B,Track.Alphabet.h,letters]
  have h : Nat.log2 (3*1053+2)=11 := by
    have a : 11 ≤ Nat.log2 (3*1053+2) := (Nat.le_log2 (by decide)).mpr (by decide)
    have b : Nat.log2 (3*1053+2) < 12 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  rw [h]

theorem eight : source.size=8 := rfl
theorem rules : List.ofFn source.rules=Track.Shape.appendants payload := rfl
theorem blank : encoding.left.bits=[false] ∧ encoding.right.bits=[false] := ⟨rfl,rfl⟩

variable {m : Nat} (p : Table m) (s : State m)

def script := attach s.x s.y s.pc.val (tape p)
def initial := start (script p s)
def cells := Deck.input (initial p s)
def word := alphabet.input machine (cells p s)
def input := Weave.input (word p s)
def board := encoding.row (input p s)

theorem initialized :
    Travel (script p s) (initial p s) (embed (Script.initial p s)) :=
  load s.x s.y s.pc.val (tape p)

theorem correct :
    Halts (step program (script p s)) (stopped program) (initial p s) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (initialized p s).halts.trans
    ((run s.x s.y s.pc.val (tape p) (Script.initial p s)).trans (Script.correct p s))

theorem fixed :
    Halts CTS.next CTS.halted (CTS.initial source (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Deck.correct program (initial p s)
  exact (alphabet.correct machine (Deck.nonempty program) (Deck.present (initial p s)) safe).trans
    (h.trans (correct p s))

theorem moving : report (board p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (Weave.QueueRun.decoded _ _).trans (fixed p s)

end Rule30.DoubleRelay.Bobbin.Script.Boot
