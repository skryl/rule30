import Rule30.BobbinLogicTailPrimeEpochSwitchCascade

/-!
A write controls a later write at every rank, on the original
uninterrupted orbit. Fix the first new counter bit at the enabling
value of the next test. Both values of its second bit, the previous
test output, occur with the same old target and any given higher word.
The two cases give opposite target writes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open EpochCycle (Digits)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def samples (s : Tape) (R : Nat → Nat) (i j k : Nat) := entry s i k (R (i+j))

variable {s : Tape} {d : Nat} {R : Nat → Nat} {g : Nat → Chain.Signs}

theorem Tower.words (h : Tower s d R) (i : Nat) : Digits (samples s R i) := by
  intro j k
  unfold samples entry atGate
  rw [Nat.mul_add,←Nat.pow_add,
    show 2^i*k+2^(i+j)+Chain.delay i=2^i*k+Chain.delay i+2^(i+j) by omega]
  exact h.digits _ _

/-- Every finite input word is carried to one particular output
    word and can be recovered from that output. The words are actual
    registers on this orbit. The permutation may depend on the orbit. -/
theorem Tower.transfer (h : Tower s d R) (i m : Nat) (v : Fin m → Bool) :
    ∃w : Fin m → Bool,(∃k<2^m, EpochCycle.read (samples s R i) m k=v ∧
      EpochCycle.read (samples s R i) m (k+1)=w) ∧
      ∀k,EpochCycle.read (samples s R i) m k=v ↔
        EpochCycle.read (samples s R i) m (k+1)=w := by
  have f := h.words i
  have z : Digits (fun j k => samples s R i j (k+1)) := by
    intro j k
    dsimp only
    rw [show k+2^j+1=k+1+2^j by omega]
    exact f j _
  exact f.transfer z m v

/-- The earlier test computes 'bit' and the next test consumes it.
    No intermediate row has been replaced or initialized separately. -/
def Route (s : Tape) (R : Nat → Nat) (g : Nat → Chain.Signs)
    (i m : Nat) (upper : Nat → Bool) (old bit : Bool) (k : Nat) :=
  let a := entry s i (2*k)
  let b := entry s (i+1) k
  let c := entry s (i+1) (k+1)
  let p := g i
  let q := g (i+1)
  entry s i (2*k+1)=b ∧
  b (R (i+1))=(!q.l) ∧
  b (R (i+2))=bit ∧
  bit=(a (R (i+2)) ^^ (p.z ^^ ((a (R i) ^^ p.l) && (a (R (i+1)) ^^ p.r)))) ∧
  b (R (i+3))=old ∧ c (R (i+3))=(old ^^ (bit ^^ (q.z ^^ q.r))) ∧
  ∀j<m,b (R (i+4+j))=upper j

theorem Tower.route (h : Tower s d R) (v : Connected s R g)
    (i m : Nat) (upper : Nat → Bool) (old bit : Bool) :
    ∃p<2^(3+m),∀t,Route s R g i m upper old bit (p+2^(3+m)*t) := by
  let word : Fin (3+m) → Bool := fun j =>
    if j.val=0 then !(g (i+1)).l else if j.val=1 then bit else if j.val=2 then old
      else upper (j.val-3)
  have f := h.words (i+1)
  obtain ⟨p,l,e⟩ := f.find _ word
  refine ⟨p,l,fun t => ?_⟩
  let k := p+2^(3+m)*t
  let b := entry s (i+1) k
  have a (j : Nat) (q : j<3+m) : b (R (i+1+j))=word ⟨j,q⟩ :=
    (f.fixed q p t).trans (congrFun e ⟨j,q⟩)
  have x : b (R (i+1))=(!(g (i+1)).l) := a 0 (by omega)
  have y : b (R (i+2))=bit := a 1 (by omega)
  have z : b (R (i+3))=old := a 2 (by omega)
  obtain ⟨j,c⟩ := (v i).2.2 k
  have u := congrArg Prod.snd c
  dsimp only [counter] at u
  refine ⟨j,x,y,y.symm.trans u,z,?_,fun r w => ?_⟩
  · have gate := ((v (i+1)).1.2 k).2.2.2
    change entry s (i+1) (k+1) (R (i+3))=
      (b (R (i+3)) ^^ ((g (i+1)).z ^^
        ((b (R (i+1)) ^^ (g (i+1)).l) && (b (R (i+2)) ^^ (g (i+1)).r)))) at gate
    rw [x,y,z] at gate
    exact gate.trans ((show ∀a b l r z : Bool,
      (a ^^ (z ^^ (((!l) ^^ l) && (b ^^ r))))=(a ^^ (b ^^ (z ^^ r)))
      by decide) _ _ _ _ _)
  have q := a (3+r) (by omega)
  rw [show i+1+(3+r)=i+4+r by omega] at q
  simpa only [word,if_neg (show 3+r≠0 by omega),if_neg (show 3+r≠1 by omega),
    if_neg (show 3+r≠2 by omega),Nat.add_sub_cancel_left] using q

/-- The same finite row provides the paired writes at every depth.
    The launch witnessing a selected higher word can depend on it. -/
theorem routed :
    ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g ∧
      ∀i m upper old bit,∃p<2^(3+m),∀t,
        Route (input false empty) R g i m upper old bit (p+2^(3+m)*t) := by
  obtain ⟨d,R,g,h,c⟩ := connected
  exact ⟨d,R,g,h,c,h.route c⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
