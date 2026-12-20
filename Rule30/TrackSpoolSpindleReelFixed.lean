import Rule30.TrackSpoolSpindleReelEcho

/-!
A full padded controller command and the next write epoch, including
the specialization to the fixed eight-rule source. The halt statement
remains about that source. The physical result is a finite trace.
-/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile.Ivy.Fifo (Word)
open Pass (depth)
open DoubleRelay.Bobbin
set_option maxHeartbeats 4500000
set_option maxRecDepth 4000

def seed (P w : Word) (f : Mask) := board P (depth w) (echo P (depth w) f) w
def limit (w : Word) := Burst.limit w+1
def observe (P : Word) (x : Row) (n c i : Nat) : Switch.Config P :=
  if i=2*n+3 then echoed P x n c else prior P x n (P.length+1) c i

theorem through (P : Word) {w : Word} {k : Nat} (f : Mask) (l : w.length%2^(k+2)=2^k)
    {i : Nat} (g : i≤limit w) :
    let c := Switch.source P w
    observe P (seed P w f) (depth w) w.length i=
      iterateSource CTS.next c (Code.elapsed c i) := by
  have h := installed P w (depth w) (echo P (depth w) f)
  have e : limit w=2*depth w+3 := rfl
  dsimp only
  rw [observe,←e]
  split
  · subst i
    exact h.successor l
  have r := Nat.mod_le w.length (2^(k+2))
  rw [l] at r
  exact h.through (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) r) (by unfold limit at *;omega)

variable {α : Type}

theorem command (a : Track.Alphabet α) (c : Track.Controller α)
    {w : List α} {u : Word} (f : Mask)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (ready : Track.Ready c w) (loaded : a.Represents c w u) :
    let P := a.program c
    let x := seed P u f
    let m := middle P x (depth u) (P.length+1) u.length
    let v := Switch.Command.unpack m.tape
    m=Switch.source P v ∧
      (if Track.kind c w = .halt then ∃n,v=List.replicate n false
       else a.Represents c (Track.step c w) v) ∧
      (echoed P x (depth u) u.length).tape=v.flatMap output ∧
      (∀i,i≤limit u → observe P x (depth u) u.length i=
        iterateSource CTS.next (Switch.source P u) (Code.elapsed (Switch.source P u) i)) := by
  obtain ⟨k,l,q⟩ := a.simulate c ne ready loaded
  let P := a.program c
  let x := seed P u f
  have h := installed P u (depth u) (echo P (depth u) f)
  have t : middle P x (depth u) (P.length+1) u.length=Switch.source P (Track.Select P u k) :=
    h.selected l
  have e := h.reread
  rw [h.result l] at e
  dsimp only
  rw [t,show (Switch.source P (Track.Select P u k)).tape=
    Weave.input (Track.Select P u k) from rfl,Switch.Command.recover]
  exact ⟨rfl,q,e,fun _ g => through P f l g⟩

theorem fixed (x : Nat) (f : Mask) :
    let w := Switch.Universal.word x
    let y := seed Track.Fixed.P w f
    ∀i,i≤limit w → observe Track.Fixed.P y (depth w) w.length i=actual w i := by
  let a := Weave.Counter.Small.symbols DoubleRelay.Bobbin.Universal.size
  let p := DoubleRelay.Bobbin.Universal.program
  let s := Track.Fixed.start x
  have l := Weave.Counter.Small.present s
  have g : Track.Ready (Weave.Counter.Small.machine p) (Weave.Counter.Small.input s) :=
    (Weave.Counter.Small.correct p s).1 0 l
  exact (command a (Weave.Counter.Small.machine p) f (Weave.Counter.Small.nonempty p)
    g (a.represents _ l)).2.2.2

theorem fixedInput {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) (f : Mask) :
    let x := DoubleRelay.Bobbin.Universal.number p s
    let w := Switch.Universal.word x
    let c := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    let y := seed Track.Fixed.P w f
    (∀i,i≤limit w →
      observe Track.Fixed.P y (depth w) w.length i=iterateSource CTS.next c (Code.elapsed c i)) ∧
    (Halts CTS.next CTS.halted c ↔ Halts (Two.step p) (Two.stopped p) s) :=
  ⟨fixed _ f,Track.Fixed.correct p s⟩

end Rule30.TrackSpool.Spindle.Reel
