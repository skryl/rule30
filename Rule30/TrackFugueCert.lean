import Rule30.TrackFugueControl
import Rule30.TrackFugueContinuous

/-! Locate every parent in the literal Y pass by its command number.
The two X outputs come from exactly phases two and three. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 3200
set_option maxHeartbeats 4000000

def wholeScript (b : Bool) := (List.range 8).flatMap (script b)
def relative (b : Bool) (r : Record) := (ledger ((tile b).take r.owner)).length+r.offset
def rule (n : Nat) := (Weave.program table).rules ⟨(4+n)%8,by change _<8;omega⟩
def highs (b : Bool) := (List.range 160).filter fun n => (ledger (tile b))[n]?.getD false

theorem literal_order (b : Bool) :
    (wholeScript b).length=16 ∧
    (wholeScript b).map (relative b)=highs b ∧
    (gather b).map (relative b)=(highs b).filter (fun n => !(rule n).isEmpty) ∧
    (gather b).map (fun r => rule (relative b r))=(tile (!b)).map Weave.letter := by
  cases b <;> decide +kernel

theorem local_command (b : Bool) (j : Fin 8) :
    let r := record b j.val
    let n := relative b r
    n<160 ∧ (ledger (tile b))[n]?=some true ∧ rule n=Weave.letter r.label := by
  cases b <;> decide +revert +kernel

theorem phase_Y (w : Word) (k : Nat) : (Code.epoch (start w) (2*k+1)).phase.val=4 := by
  rw [Code.epoch,at_X,start,Weave.first]
  rfl

theorem location (u v : Word) (a : Bool) (k : Nat) (j : Fin 8) :
    let c := Code.epoch (start (u++a::v)) (2*k+1)
    let b := hot a k
    let r := record b j.val
    let n := 160*u.length+relative b r
    c.tape[n]?=some true ∧
    (Weave.program table).rules ⟨(c.phase.val+n)%8,by change _<8;omega⟩=
      Weave.letter (digit (!b) j.val) := by
  have h := local_command (hot a k) j
  have l := emitted (hot a k) j
  dsimp only at h l ⊢
  simp only [phase_Y,show (4+(160*u.length+relative (hot a k) (record (hot a k) j.val)))%8=
    (4+relative (hot a k) (record (hot a k) j.val))%8 by omega,←l.2.2.2.2.1]
  refine ⟨?_,h.2.2⟩
  have e : turn (u++a::v) k=turn u k++hot a k::turn v k := by
    unfold turn hot exchange
    split <;> simp
  have f : ledger (letters (turn (u++a::v) k))=
      ledger (letters (turn u k))++(ledger (tile (hot a k))++ledger (letters (turn v k))) := by
    simp only [e,letters,ledger,List.flatMap_append,List.flatMap_cons]
  have g : (ledger (tile (hot a k))).length=160 := by
    generalize hot a k=p;cases p <;> rfl
  rw [at_Y,f,List.getElem?_append_right (by rw [(cost _).2,size];omega),
    (cost _).2,size,Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [g];omega)]
  exact h.2.1

theorem arbitrary_silence (z : Word) (l : 7≤z.length) (t : Nat) :
    ¬alarm.fires (run (install.row z) t) := by
  rw [unroll]
  intro h
  apply quiet _ _ _ (subpattern h)
  rw [layout_size]
  unfold here;omega

theorem limit :
    let z := List.replicate 8 false
    Halts CTS.next CTS.halted (input z) ∧ ¬alarm.eventually (install.row z) := by
  let z := List.replicate 8 false
  constructor
  · change Weave.Stops machine.compile (true,z)
    rw [Weave.Machine.terminal]
    exact ⟨4,rfl⟩
  rintro ⟨t,h⟩
  exact arbitrary_silence z (by decide) t h

end Rule30.TrackFugue
