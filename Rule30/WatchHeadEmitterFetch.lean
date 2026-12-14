import Rule30.WatchHeadEmitterTable

/-!
Reading the selected record needs neither table size nor bank
number from outside. The first absent continuation bit and both
write counts are supplied by the selected channel.
-/
namespace Rule30.HeadEmitter
open HeadRom (read End load span table emit)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)

def readout (x : Row) := channel (select x) x

theorem endRead {x y : Row} {n : Nat}
    (h : ∀ i≤1+5*n,read x i=read y i) (a : End y n) : End x n := by
  exact ⟨(h _ (by omega)).trans a.1,fun i l => (h _ (by omega)).trans (a.2 i l)⟩

theorem fieldRead {x y : Row} {n : Nat}
    (h : ∀ i≤1+5*n,read x i=read y i) (k : Nat) (a : k≤2) :
    HeadRom.field x n k=HeadRom.field y n k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [HeadRom.field,HeadRom.field,Plan.Packed.pack_bit,Plan.Packed.pack_bit]
  by_cases p : i<n
  · rw [h _ (by omega)]
  rw [decide_eq_false p];rfl

theorem transfer {x y : Row} {n : Nat}
    (h : ∀ i≤1+5*n,read x i=read y i) :
    load x n=load y n := by
  rw [HeadRom.load,HeadRom.load,fieldRead h 1 (by decide),fieldRead h 2 (by decide)]

theorem available (c : Bool) (p : Catalog) (j : Nat) (w : Word) {t : Nat}
    (h : First (state c p j w) t) (i : Nat) (a : i≤1+5*span (output c p j w)) :
    read (readout (frame (state c p j w) t)) i=
      read (HeadRom.state (source p (bank c p j w)) p.marker j w) i := by
  rw [readout,picked c p j w h,(arrival ..).mp h]
  apply lookup
  have e : span (output c p j w)≤HeadRom.limit (source p (bank c p j w)) :=
    HeadRom.fits (source p (bank c p j w)) j w
  unfold record HeadRom.program HeadRom.boundary
  dsimp only
  omega

theorem issued (c : Bool) (p : Catalog) (j : Nat) (w : Word) {t : Nat}
    (h : First (state c p j w) t) :
    let y := readout (frame (state c p j w) t)
    End y (span (output c p j w)) ∧ load y (span (output c p j w))=table (output c p j w) := by
  have g := available c p j w h
  exact ⟨endRead g (HeadRom.size (source p (bank c p j w)) p.marker j w),
    (transfer g).trans (HeadRom.command (source p (bank c p j w)) p.marker j w)⟩

theorem payload (c : Bool) (p : Catalog) (j : Nat) (w : Word) {t : Nat}
    (h : First (state c p j w) t) (i : Nat) (a : i<span (output c p j w)) :
    let y := readout (frame (state c p j w) t)
    let v := output c p j w
    read y (1+(5*i+3))=decide (i<v.length) ∧ read y (1+(5*i+4))=v[i]?.getD false := by
  dsimp only
  rw [available _ _ _ _ h _ (by omega),available _ _ _ _ h _ (by omega)]
  exact HeadRom.signal (source p (bank c p j w)) p.marker j w i a

end Rule30.HeadEmitter
