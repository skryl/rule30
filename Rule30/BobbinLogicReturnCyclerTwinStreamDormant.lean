import Rule30.BobbinLogicReturnCyclerTwinStreamInk

/-! A dormant field can survive both branches. Two fixed connectors
activate it for exactly one lap. All four histories have the same
length. The payload encoding uses only labels one and two. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def idle : Bool → Tape
  | false => [0,0,4,0,1,0]
  | true => [4,0,1,0,0,0]

def key : Bool → Tape
  | false => [0,0,0,0]
  | true => [4,0,1,0]

def rest (b : Bool) := key b ++ [1,0]

def quiet (b : Bool) := zeros 68 ++ idle b
def active (b : Bool) := zeros 68 ++ rest b
def first : Tape := [3,1,0,3,3,0,0,0,0,3,3]
def last : Tape := [3,1,0,0,0,0,3,3,0,0,0,0,3,3]

def cover (n : Nat) (u : Tape) := Drift.convert (zeros n) (zeros n) u
def openField := cover 68 first
def closeField := cover 68 last

def pack (u : Tape) := bank (Fifo.steer 0 0 u)

theorem keepOne (s : Tape) (d : Bool)
    (h : s=zeros 64 ∨ s=zeros 68 ∨ (∃b,s=idle b) ∨ (∃b,s=key b)) :
    Sends s [numeral d] s [numeral d] := by
  apply Reel.sound
  rcases h with rfl|rfl|⟨b,rfl⟩|⟨b,rfl⟩
  · cases d <;> decide +kernel
  · cases d <;> decide +kernel
  · cases b <;> cases d <;> decide +kernel
  · cases b <;> cases d <;> decide +kernel

theorem keep (v : Word) {s : Tape}
    (h : s=zeros 64 ∨ s=zeros 68 ∨ (∃b,s=idle b) ∨ (∃b,s=key b)) :
    Sends s (bank v) s (bank v) := by
  induction v with
  | nil => exact Sends.empty _
  | cons d v ih => exact (keepOne _ d h).join ih

theorem parked (b : Bool) (v : Word) : Sends (quiet b) (bank v) (quiet b) (bank v) :=
  (keep v (Or.inr (Or.inl rfl))).thenRun (keep v (Or.inr (Or.inr (Or.inl ⟨b,rfl⟩))))

theorem write (w : Word) : Sends [1] (bank w) [1] (Fifo.middle w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons d w ih =>
    have i : Sends [1] [numeral d] [1] (Fifo.middle [d]) := by cases d <;> exact ⟨rfl,rfl⟩
    exact i.join ih

theorem read (b : Bool) (u : Tape) : Sends (active b) (pack u) (active b) u := by
  let v := Fifo.steer 0 0 u
  have i := keep v (s:=zeros 68) (Or.inr (Or.inl rfl))
  have j := keep v (s:=key b) (Or.inr (Or.inr (Or.inr ⟨b,rfl⟩)))
  exact i.thenRun (j.thenRun ((write v).thenRun (Sends.row (Exact.unlock 0 ⟨0,u⟩))))

theorem covered (n : Nat) (u : Tape) : Sends (zeros n) (cover n u) (zeros n) u :=
  Drift.realizes _ _ _ rfl

theorem openOK (b : Bool) : Sends (quiet b) openField (active b) [] := by
  apply (covered _ _).thenRun
  apply Reel.sound
  cases b <;> decide +kernel

theorem closeOK (b : Bool) : Sends (active b) closeField (quiet b) [] := by
  apply (covered _ _).thenRun
  apply Reel.sound
  cases b <;> decide +kernel

theorem emit (b : Bool) (u : Tape) :
    Sends (quiet b) (openField++pack u++closeField) (quiet b) u := by
  have i := ((openOK b).join (read b u)).join (closeOK b)
  rw [List.nil_append,List.append_nil] at i
  exact i

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
