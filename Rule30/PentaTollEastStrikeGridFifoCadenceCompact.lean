import Rule30.PentaTollEastStrikeGridFifoCadenceOverlay
import Rule30.DoubleRelayBobbinScriptBootDigits

/-! The short field encodes the universal interpreter's actual initial
register. Read from site eight in the original physical row, it suffices
to reconstruct the entire literal queue. It does not encode any future
command, execution length or guessed verdict. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Overlay
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Script.Boot (digits field)
open Track.Latch.Fixed (alphabet word)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1500

def code (z : Nat) := field (digits z) []

def parse (a : Nat) : Word → Option Nat
  | false::_ => some a
  | true::b::v => parse (2*a+b.toNat) v
  | _ => none

theorem readField (w v : Word) (a : Nat) :
    parse a (field w []++v)=some (Script.Boot.value a w) := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [field,List.cons_append,List.cons_append,parse,ih,Script.Boot.value]

theorem recovered (z : Nat) (v : Word) : parse 0 (code z++v)=some z := by
  rw [code,readField,Script.Boot.decode]

theorem different {x y : Nat} (l : code x <+: code y) : x=y := by
  obtain ⟨v,e⟩ := l
  have h := recovered y []
  rw [List.append_nil,←e,recovered] at h
  exact Option.some.inj h

theorem compact (z : Nat) : (code z).length≤2*z.log2+3 := by
  rw [code,Script.Boot.field_length,List.length_nil]
  have := Script.Boot.width z
  omega

def capture (x : Row) (m : Nat) := List.ofFn fun i : Fin m => x (8+↑i.val)

theorem captured (P w u : Word) : capture (mounted P w u) u.length=u := by
  unfold capture
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ b
  rw [List.getElem_ofFn]
  exact appears P w u i b

theorem aligned {P w v : Word} {z y : Nat}
    (eq : ∀i : Nat,i<(code z).length → i<(code y).length →
      mounted P w (code z) (8+↑i)=mounted P v (code y) (8+↑i)) : z=y := by
  have e (i : Nat) (a : i<(code z).length) (b : i<(code y).length) :
      (code z)[i]=(code y)[i] := by rw [←appears P w _ i a,←appears P v _ i b,eq i a b]
  rcases Nat.le_total (code z).length (code y).length with h|h
  · exact different (List.isPrefix_iff_getElem.mpr ⟨h,fun i a => e i a _⟩)
  exact (different (List.isPrefix_iff_getElem.mpr ⟨h,fun i b => (e i _ b).symm⟩)).symm

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def start := code (Universal.number p s)

theorem size : (start p s).length≤(word p s).length := by
  have l := compact (Universal.number p s)
  have f : (Track.Latch.Fixed.cells p s).length=2^((Universal.number p s).log2+1) := by
    rw [Track.Latch.Fixed.cells,Weave.Counter.Small.input,List.length_map,Weave.Counter.compact,
      Weave.Counter.length,Weave.Counter.width,Weave.Counter.level]
    rw [show (Universal.initial p s).y=0 from rfl,Nat.max_zero];rfl
  have k : (Universal.number p s).log2+1<2^((Universal.number p s).log2+1) := Nat.lt_two_pow_self
  rw [start,word,TrackLyric.Half.full _ _ _ (Startup.localStart p s),
    Startup.exactStride,TrackLyric.Sender.magnitude,f]
  omega

def machine := packedBoard Track.Latch.Fixed.P (word p s) (start p s) (size p s)

theorem register :
    parse 0 (capture (machine p s).x (start p s).length)=some (Universal.number p s) := by
  dsimp only [machine,packedBoard]
  rw [captured]
  simpa only [List.append_nil] using recovered (Universal.number p s) []

def rebuild (z : Nat) :=
  Track.Latch.input alphabet Track.Latch.Fixed.controller
    (Weave.Counter.Small.input (⟨Universal.entry,z,0⟩ : Two.Config (Fin Universal.size)))

theorem restored :
    (parse 0 (capture (machine p s).x (start p s).length)).map rebuild=some (word p s) := by
  rw [register]
  rfl

theorem agrees {m : Nat} (q : Fin m → Two.Instr (Fin m)) (u : Two.Config (Fin m))
    (e : ∀i : Nat,i<(start p s).length → i<(start q u).length →
      (machine p s).x (8+↑i)=(machine q u).x (8+↑i)) :
    Halts (Two.step p) (Two.stopped p) s ↔ Halts (Two.step q) (Two.stopped q) u := by
  dsimp only [machine,packedBoard,start] at e
  have k : Universal.number p s=Universal.number q u :=
    aligned (P:=Track.Latch.Fixed.P) (w:=word p s) (v:=word q u) e
  rw [←Universal.fixed p s,←Universal.fixed q u,k]

theorem observations (cut : Nat) :
    let a := machine p s
    ((∃i,cut≤i ∧ Quarter.high a i) ↔ Halts (Two.step p) (Two.stopped p) s) ∧
    ((∃t,cut≤t ∧ Plate.alarm.fires (run a.x t)) ↔ Quarter.heard a) :=
  both (Track.Latch.Fixed.correct p s) (start p s) (size p s) cut

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Overlay
