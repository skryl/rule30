import Rule30.CopperChordWord

/-! Start at phase two of the same eight-rule table. A single literal high writes a complete false record. Five empty actions bring both inputs to a standard Latch launch. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false
open Track.Latch.Pair (payload)
variable (h : Nat)

def table := Track.Latch.source payload
def phase (i : Fin 8) : Fin table.size := ⟨(i.val+2)%8,by change _ <8;omega⟩
def source : CTS.Program := ⟨8,by decide,fun i => table.rules (phase i)⟩
def view (s : CTS.Config source) : CTS.Config table := ⟨phase s.phase,s.tape⟩
def go (b : Bool) := b :: (List.replicate 5 false ++ Weave.input (block h))
def root (b : Bool) := CTS.initial source (go h b)

theorem step (s : CTS.Config source) : view (CTS.next s)=CTS.next (view s) := by
  rcases s with ⟨p,w⟩
  cases w with
  | nil => rfl
  | cons b w =>
    have z : phase ⟨(p.val+1)%8,by omega⟩=
        ⟨((phase p).val+1)%table.size,Nat.mod_lt _ table.positive⟩ := by
      apply Fin.ext
      change ((p.val+1)%8+2)%8=((p.val+2)%8+1)%8
      omega
    change (⟨phase ⟨(p.val+1)%8,by omega⟩,if b then w++table.rules (phase p) else w⟩ :
       CTS.Config table)=_
    rw [z]
    rfl

theorem advance (s : CTS.Config source) (j : Nat) :
    view (iterateSource CTS.next s j)=iterateSource CTS.next (view s) j := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [iterateSource,iterateSource,ih,step]

theorem boot (b : Bool) :
    view (iterateSource CTS.next (root h b) 6)=Track.Latch.initial payload (input h b) := by
  cases b
  · simp only [root,go,iterateSource,CTS.next,CTS.initial,List.replicate_succ,List.replicate_zero,
      List.cons_append,List.nil_append,Bool.false_eq_true,if_false]
    change (⟨phase 6,Weave.input (block h)⟩ : CTS.Config table) =
      ⟨phase 6,Weave.input (block h)⟩
    rfl
  have t : Weave.input (block h++[false])=Weave.input (block h)++Weave.input [false] :=
    List.flatMap_append
  change (⟨phase 6,Weave.input (block h)++Weave.input [false]⟩ : CTS.Config table) =
    ⟨phase 6,Weave.input (block h++[false])⟩
  rw [t]

theorem position (b : Bool) (j : Nat) :
    (iterateSource CTS.next (root h b) (6+j)).tape=
    (iterateSource CTS.next (Track.Latch.initial payload (input h b)) j).tape := by
  rw [Code.plus,←boot,←advance]
  rfl

theorem nonempty (b : Bool) (j : Nat) :
    (iterateSource CTS.next (root h b) j).tape≠[] := by
  by_cases y : j<6
  · obtain rfl|rfl|rfl|rfl|rfl|rfl : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    all_goals cases b <;> exact List.cons_ne_nil _ _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt y)
  rw [position]
  exact Track.Latch.forever payload (false,input h b) (present h b) k

theorem triple (b : Bool) (j : Nat) :
    Track.Triple (root h b) (6+j) ↔ Track.Triple (Track.Latch.initial payload (input h b)) j := by
  unfold Track.Triple Track.High
  simp only [Nat.add_assoc,position]

end Rule30.Copper.Chord
