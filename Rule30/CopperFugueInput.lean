import Rule30.CopperFugueShared

/-! One effective encoding on raw bits with a fixed 143-cell west exterior and blank east exterior. The right-hand field holds the literal interpreter and input. -/
namespace Rule30.Copper.Fugue
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding clock base
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Dial
open Queue.Flare
open Mill (base trace double)
open Mill.Socket (Hit Quiet deadline)
open Queue.Flare.Drift.Meet (station)
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Loom (address fires)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

/-- Separate the literal tape from a concatenation of complete eight-bit blocks. -/
def pack : Word → Word → Word
  | [],w => false::w
  | b::u,w => true::b::pack u w

def split : Word → Word × Word
  | true::b::t => let z := split t; (b::z.1,z.2)
  | false::w => ([],w)
  | _ => ([],[])

theorem unpack (u w : Word) : split (pack u w)=(u,w) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [pack,split,ih]

def read : Nat → Word → Ticket
  | 0,_ => []
  | t+1,w =>
    if h : 8≤w.length then ⟨w.take 8,by rw [List.length_take];omega⟩::read t (w.drop 8)
    else []

theorem extract (x : Ticket) (n : Nat) (l : x.length≤n) : read n (heads x)=x := by
  induction x generalizing n with
  | nil =>
    cases n
    · rfl
    rw [read,dif_neg (by decide : ¬8≤(heads []).length)]
  | cons a x ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      have e : 8≤(heads (a::x)).length := by rw [size,List.length_cons];omega
      rw [read,dif_pos e]
      rw [List.cons.injEq]
      constructor
      · apply Subtype.ext
        change (heads (a::x)).take 8=a.val
        rw [heads,List.flatMap_cons]
        exact List.take_left' a.property
      rw [heads,List.flatMap_cons,List.drop_left' (show (top a).length=8 from a.property)]
      exact ih _ (by rw [List.length_cons] at l;omega)

def seedWord (u : Word) (x : Ticket) := pack u (heads x)
def layout (P b : Word) : Seal.Layout :=
  let z := split b
  install P z.1 (read z.2.length z.2)
def encoder (P : Word) := Seal.encode (layout P)

theorem initialized (P u : Word) (x : Ticket) :
    (encoder P).row (seedWord u x)=board P u x := by
  rw [encoder,Seal.encoded,layout,seedWord,unpack]
  dsimp only
  rw [extract _ _ (by rw [size];omega)]
  rfl

end Rule30.Copper.Fugue
