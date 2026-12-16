import Rule30.DoubleRelayBobbinScriptDeck
import Rule30.DoubleRelayBobbinTrackTiming

/-! The stopping label broadcasts from the unique separator and rewrites each cell unchanged. Every other label uses its original action. The separator or report is preserved even inside a pending test. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {Q : Type} {p : Program Q} {w : List (Cell Q)}

def key : Cell Q → Bool
  | .seam _ | .report _ _ => true
  | _ => false

def markers (w : List (Cell Q)) := (w.filter key).length

def controller (p : Program Q) : Controller (Cell Q) where
  kind x := if Deck.action p x=.halt then .broadcast else Deck.action p x
  flag x := if Deck.action p x=.halt then key x else Deck.flag p x
  output b x := if Deck.action p x=.halt then [x] else Deck.out p b x

theorem nonempty (p : Program Q) (x : Cell Q) (b : Bool)
    (_h : (controller p).kind x≠.halt) : (controller p).output b x≠[] := by
  rw [controller]
  dsimp only
  split
  · simp
  exact Deck.nonempty _ _ _ ‹_›

theorem small (p : Program Q) (x : Cell Q) (b : Bool) :
    ((controller p).output b x).length≤2 := by
  simp only [controller]
  split
  · simp
  exact Deck.small _ _ _

theorem mark_plain (q : Q) (u : Deck.Bank) :
    ((u.map (Cell.plain q)).filter key)=[] := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,List.filter_cons,ih];rfl

theorem mark_load (q : Q) (u v : Deck.Bank) : markers (Deck.load q u v)=1 := by
  rw [markers,Deck.load,List.filter_append,List.filter_cons,mark_plain,mark_plain]
  rfl

theorem mark_letter (p : Program Q) (x : Cell Q) (b : Bool) :
    markers (Deck.out p b x)=(key x).toNat := by
  cases x with
  | plain q a =>
    rw [Deck.out]
    split
    · rfl
    rw [markers,mark_plain];rfl
  | seam q => rw [Deck.out];split <;> rfl
  | held q a => rfl
  | report q d => rw [Deck.out,markers,List.filter_cons,mark_plain];rfl

theorem mark_append (u v : List (Cell Q)) :
    markers (u++v)=markers u+markers v := by
  simp only [markers,List.filter_append,List.length_append]

theorem mark_cons (a : Cell Q) (u : List (Cell Q)) :
    markers (a::u)=(key a).toNat+markers u := by
  rw [markers,markers,List.filter_cons]
  cases key a <;> simp [Nat.add_comm]

theorem mark_map (p : Program Q) (b : Bool) (w : List (Cell Q)) :
    markers (w.flatMap ((Deck.controller p).output b))=markers w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons,mark_append,ih,mark_cons]
    exact congrArg (·+markers w) (mark_letter ..)

theorem mark_scan (p : Program Q) (b : Bool) (w : List (Cell Q)) :
    markers (sweep (Deck.controller p) b w)=markers w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rw [sweep,mark_append,ih,mark_cons]
    exact congrArg (·+markers w) (mark_letter ..)

structure Good (p : Program Q) (w : List (Cell Q)) : Prop where
  safe : Safe (Deck.controller p) w
  marker : markers w=1

def Done (p : Program Q) (w : List (Cell Q)) :=
  kind (Deck.controller p) w=.halt

theorem Good.active (g : Good p w) : w≠[] := by
  intro e
  have h := g.marker
  rw [e] at h
  contradiction

theorem Good.ready (g : Good p w) : Ready (Deck.controller p) w := g.safe 0 g.active

theorem Good.next (g : Good p w) (h : ¬ Done p w) :
    Good p (Track.step (Deck.controller p) w) := by
  refine ⟨fun n => g.safe (n+1),?_⟩
  unfold Done at h
  rw [Track.step]
  split
  · contradiction
  · rw [mark_map,g.marker]
  · rw [mark_scan,g.marker]
  rw [mark_map,g.marker]

theorem loaded (p : Program Q) (s : Config Q) : Good p (Deck.input s) :=
  ⟨(Deck.correct p s).1,mark_load ..⟩

end Rule30.DoubleRelay.Bobbin.Script.Latch
