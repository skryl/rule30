import Rule30.TrackSpoolSpindlePassPhase

/-!
Whole X and Y tapes and the physical phase site on every phase-zero
thinning of the literal fixed source. The input length fixes the
horizon and every stock site. The next high phase needs a different
substitution, which is outside this theorem.
-/
namespace Rule30.TrackSpool.Spindle.Pass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option maxHeartbeats 4500000
set_option maxRecDepth 3200

variable {n k m : Nat} {w : Word}

theorem round (P : Word) (l : w.length=2^k*m) :
    Switch.round P w k=(false,retained k 0 w) := by
  induction k generalizing m with
  | zero => rw [kept];rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at l
    change (Track.machine P).turn (Switch.round P w k)=_
    rw [ih l,Track.halve,sizeRetained k _ _ l,decide_eq_false (by omega),turn]

theorem epochs (l : w.length=2^k*m) :
    actual w (2*k)=⟨Weave.slot false,Weave.input (retained k 0 w)⟩ ∧
    actual w (2*k+1)=⟨Weave.slot false,(retained k 0 w).flatMap output⟩ ∧
    actual w (2*k+2)=⟨Weave.slot (decide (m%2=1)),Weave.input (retained (k+1) 0 w)⟩ := by
  let P := Track.Fixed.P
  have g := Switch.epoch P w k false
  have q := Switch.epoch P w k true
  have e := Switch.epoch P w (k+1) false
  have r : Switch.round P w (k+1)=
      (decide (m%2=1),retained (k+1) 0 w) := by
    change (Track.machine P).turn (Switch.round P w k)=_
    rw [round _ l,Track.halve,sizeRetained k _ _ l,turn]
  rw [round _ l] at g q
  rw [r,Nat.mul_succ] at e
  have a (i : Nat) : actual w i=Code.epoch (Switch.source P w) i := Code.source _ _
  rw [a,a,a,←Spindle.records P]
  exact ⟨g,q,e⟩

theorem fixed (u : k<n) (l : w.length=2^k*m) :
    let x := row n w
    readFirst x n k w.length=actual w (2*k) ∧
    readSecond x n k w.length=actual w (2*k+1) ∧
    readFirst x n (k+1) w.length=actual w (2*k+2) := by
  obtain ⟨s,t,r⟩ := epochs l
  obtain ⟨a,b,c⟩ := phases u l
  have h := (mounted n w).1
  dsimp only
  rw [s,t,r,readFirst,readFirst,readSecond,a,b,c,h.bytes (Nat.le_of_lt u),
    h.records u,h.bytes u]
  exact ⟨rfl,rfl,rfl⟩

def depth (w : Word) := (Switch.factor w.length).1+1
def seed (w : Word) := row (depth w) w

theorem aligned (h : 0<w.length) (u : k<depth w) :
    ∃m,w.length=2^k*m := by
  have e := Switch.shape h
  unfold Switch.full at e
  refine ⟨2^((Switch.factor w.length).1-k)*(2*(Switch.factor w.length).2+1),?_⟩
  rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by unfold depth at u;omega)]
  exact e

theorem all (w : Word) (h : 0<w.length) :
    let n := depth w
    let x := seed w
    (∀r,r<0 ∨ pitch n*↑(w.length+1)≤r → x r=false) ∧
    (∀k,k<n → readFirst x n k w.length=actual w (2*k) ∧
      readSecond x n k w.length=actual w (2*k+1) ∧
      readFirst x n (k+1) w.length=actual w (2*k+2)) ∧
    (readFirst x n n w.length).phase=Weave.slot true := by
  dsimp only
  refine ⟨(mounted (depth w) w).2.2,?_,?_⟩
  · intro k l
    obtain ⟨m,g⟩ := aligned h l
    exact fixed l g
  have g := Switch.shape h
  unfold Switch.full at g
  have z := (phases (n:=depth w) (Nat.lt_succ_self _) g).2.2
  rw [decide_eq_true (by omega)] at z
  exact congrArg Weave.slot z

theorem fixedInput {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    let w := Switch.Universal.word (DoubleRelay.Bobbin.Universal.number p s)
    let c := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    let x := seed w
    let n := depth w
    (∀k,k<n →
      readFirst x n k w.length=iterateSource CTS.next c (Code.elapsed c (2*k)) ∧
      readSecond x n k w.length=iterateSource CTS.next c (Code.elapsed c (2*k+1)) ∧
      readFirst x n (k+1) w.length=iterateSource CTS.next c (Code.elapsed c (2*k+2))) ∧
    (Halts CTS.next CTS.halted c ↔ Halts (Two.step p) (Two.stopped p) s) := by
  intro w c x n
  refine ⟨?_,Track.Fixed.correct p s⟩
  intro k l
  by_cases y : 0<w.length
  · exact (all w y).2.1 k l
  have d : w.length=0 := by omega
  have f : w.length=2^k*0 := by omega
  exact fixed l f

end Rule30.TrackSpool.Spindle.Pass
