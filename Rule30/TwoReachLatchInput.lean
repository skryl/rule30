import Rule30.TwoReachLatch

/-!
An effective finite installation with fixed periodic tails. Only the
contents vary with the two registers and the program at fixed label
count, entry, horizon and compression policy.
-/
namespace Rule30.Two.Feedback.Five.Device

def span (d : Device) := d.turns+d.delay

def encode (f : List Bool → Device) (s : State) :=
  patch Parity.period (fun u => -66*↑(f u).span) (fun u => 72*(f u).span+8)
    (fun u => (f u).board s)

theorem encoded (f : List Bool → Device) (s : State) (u : List Bool) :
    (encode f s).row u=(f u).board s := by
  apply patched
  · intro i hi
    let n := (f u).span
    let j := (-66*(n:Int)-i-1).toNat
    have v : Parity.period.read j=decide (j%2=0) := by
      exact (show ∀ r : Fin Parity.period.bits.length,
          Parity.period.bits.get r=decide (r.val=0) by decide) ⟨_,Nat.mod_lt j Parity.period.positive⟩
    change i< -66*n at hi
    change Parity.period.read j=seed (f u) _ _ (i-6*↑n)
    rw [v,seed,if_pos (by omega),exterior _ _ _ (by unfold n span at *;omega),Wall.stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change -66*↑(f u).span+↑(72*(f u).span+8:Nat)≤i at hi
    unfold span at hi
    rw [board,placed,Wall.place,seed,if_neg (by omega),if_neg (by omega)]

end Rule30.Two.Feedback.Five.Device

namespace Rule30.Two.Reach.Fast
open Feedback.Five (Device detector)
open Feedback.Five.Latch (tape cost)
open Ray (Table Label State)
variable {m : Nat}

def source (b : Bool) (p : Table m) (q : Label m) (h : Nat) (u : List Bool) :=
  tape (script b p (Paths.parse q u) h)

def encoding (b : Bool) (p : Table m) (q : Label m) (h : Nat) :=
  Device.encode (source b p q h) 4

theorem geometry (b : Bool) (p : Table m) (q : Label m) (h : Nat) (u : List Bool) :
    let n := 2049*turns b q h
    (encoding b p q h).start u= -66*↑n ∧
    ((encoding b p q h).data u).length=72*n+8 := by
  have l : (source b p q h u).span=2049*turns b q h := by
    unfold source Device.span Device.delay Device.turns
    rw [cost,length]
    unfold Paths.parse turns
    dsimp only
    omega
  simp only [encoding,Device.encode,Feedback.patch,List.length_ofFn,l,and_self]

theorem input (b : Bool) (p : Table m) (s : State m) (h : Nat) :
    (encoding b p s.pc h).row (Paths.input s.x s.y)=install b p s h := by
  rw [encoding,Device.encoded,source,show Paths.parse s.pc (Paths.input s.x s.y)=s by
    simp [Paths.parse,Paths.input,List.count_replicate]]
  rfl

theorem family (b : Bool) (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔
      ∃ h, detector.eventually ((encoding b p s.pc h).row (Paths.input s.x s.y)) := by
  simp only [input,bounded]
  constructor
  · rintro ⟨t,v⟩
    exact ⟨t,t,by omega,v⟩
  rintro ⟨_,t,_,v⟩
  exact ⟨t,v⟩

end Rule30.Two.Reach.Fast
