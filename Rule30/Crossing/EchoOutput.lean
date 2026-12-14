import Rule30.Crossing.EchoArchive

/-!
Extract the actual NAND cell five ticks after a fourteen-cell state
arrives. Twelve more ticks later the high cell of a six-cell sender
equals that bit. Any prescribed continuation remains intact, including
when either or both late cells are edited.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
open Packet Plan.Packed Routing Strip
open Double (change)
open Switch (Pair)

def State (x : Row) (s : Pair) := Has x 0 14 (code s.1 s.2)
def value (s : Pair) := !(s.1 && s.2)
def extract : Op := ⟨17,26,0x23050bb,0⟩
def send (x : Row) (l r : Bool) := atSite (front (edit x l r) 12) (-26)

theorem safe : Protected extract :=
  protects (bs:=[true,true,true,false,true,true,false]) (by decide) (by decide +kernel)

variable {x : Row} {s : Pair}

theorem State.bank (h : State x s) : Switch.bank x (!s.1) s.1 := by
  apply Has.replace h (by decide)
  obtain ⟨c,b⟩ := s
  cases c <;> cases b <;> decide +kernel

theorem State.late (h : State x s) : pair (second x) (value s) s.2 := by
  let y : Row := fun j => if j<0 then ground j else x j
  have m : Ready y s.1 s.2 := by
    refine ⟨fun _ hi => if_pos hi,?_⟩
    intro i hi
    simpa [y] using h i hi
  have e (j : Int) (lo : 0 ≤ j) : second x j = second y j := by
    apply light_cone
    intro i hi _
    exact (if_neg (show ¬i<0 by omega)).symm
  rw [pair,e _ (by decide),e _ (by decide)]
  exact m.late

theorem State.edited (h : State x s) (l r : Bool) :
    pair (edit x l r) (value s ^^ l) (s.2 ^^ r) := by
  simp [pair,edit,change,Switch.tap,h.late.1,h.late.2]

theorem clean_send (x : Row) : send x false false = extract.turn x := by
  rw [send,edit,Double.unchanged,second,←combine,Connect.turn_eq];rfl

theorem protected_send (x : Row) (l r : Bool) :
    Same (send x l r) (extract.turn x) 0 := by
  intro j hj
  rw [←clean_send,send,send,atSite,atSite]
  apply light_cone
  intro i _ hi
  rw [edit,edit,Double.unchanged]
  exact (Double.same _ l r i (by omega)).symm

private def mask (l r : Bool) := (l.toNat <<< 26) ^^^ (r.toNat <<< 30)
private def word (s : Pair) := evolve (join 1 26 extract.bits (code s.1 s.2)) 5

private theorem mark : ∀ l r : Bool, ∀ i : Fin 30, (mask l r).testBit i.val =
    ((decide (i.val=26) && l) ^^ (decide (i.val=30) && r)) := by decide +kernel

theorem State.sender (h : State x s) (cmd : extract.Present x) (l r : Bool) :
    Switch.bank (send x l r) true (value s ^^ l) := by
  have p : Has x (-26) (26+14) (join 1 26 extract.bits (code s.1 s.2)) :=
    Has.append cmd (by rw [show -(26:Int)+↑(26:Nat)=0 by omega];exact h)
  have e : Has (edit x l r) (-26) 30 (word s ^^^ mask l r) := by
    have q := p.after (m:=30) 5 (by decide)
    intro i hi
    rw [Nat.testBit_xor,mark _ _ ⟨i,hi⟩,word,q i hi,edit,change,Switch.tap,Switch.tap,second,front]
    simp [show (-26+(i:Int)=0) ↔ i=26 by omega,show (-26+(i:Int)=4) ↔ i=30 by omega,
      Bool.xor_assoc]
    congr 1;omega
  have z := (e.after (m:=6) 12 (by decide)).replace
    (m:=6) (b:=Switch.packet true (value s ^^ l)) (by decide)
    (by obtain ⟨c,b⟩ := s;cases c <;> cases b <;> cases l <;> cases r <;> decide +kernel)
  intro i hi
  rw [z i hi,send,atSite,front]
  congr 1;omega

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
