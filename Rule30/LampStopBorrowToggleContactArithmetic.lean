import Rule30.LampStopBorrowToggleContactRun
import Rule30.LampStopBorrowToggleWriteUse

/-!
An arriving bit is the carry or borrow of an arbitrary-width arithmetic
operation. Its output can feed a further program. The same detector
handles the comparison, the alternate contact, and an intervention on
a single generated answer cell inside the serial comparison.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact
open Write.Arithmetic
open Write.Arithmetic.Pair (serial answer passes)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def set (x : Row) (r : Nat) (d : Bool) := put (run x r) 7 d
def compare (sub : Bool) (w a b : Nat) := program (serial sub w a b ++ [.read])
def intervene (x : Row) (r n : Nat) (d : Bool) :=
  put (run x (r+97+(1152*n+718))) (-10) d

variable {x y : Row} {sub s : Bool} {r w a b n : Nat} {v : List Write.Op}

theorem Landed.force (h : Landed x y s r) (d : Bool) : Landed (set x r d) y d 0 := by
  refine ⟨fun t l => by omega,?_,?_⟩
  · intro i l
    rw [run,set,put,if_neg (by omega),h.west i l]
  rw [run,set,put,if_pos rfl]

theorem Landed.number (h : Landed x (program (serial sub w a b ++ v)) s r)
    (l : a<2^w) (u : b<2^w) :
    ∃d,Fits (run x (r+97+1152*w)) (Write.Finite.install v d) ∧
      if sub then a+2^w*d.toNat=b+s.toNat+answer (run x (r+97)) w
      else a+b+s.toNat=answer (run x (r+97)) w+2^w*d.toNat := by
  rw [run_add]
  exact Write.Arithmetic.Pair.number h.ready l u

theorem Landed.ports (h : Landed x (program (serial sub w a b ++ v)) s r) (l : n<w) :
    run x (r+97+(1152*n+144)) (-25)=a.testBit n ∧
    run x (r+97+(1152*n+432)) (-25)=b.testBit n ∧
    run x (r+97+(1152*n+576)) (-19)=
      (a.testBit n ^^ b.testBit n ^^ run x (r+97+1152*n) (-19)) ∧
    run x (r+97+(1152*n+1008)) (-25)=sub := by
  simp only [run_add x (r+97)]
  exact Write.Arithmetic.Pair.ports h.ready l

theorem Landed.test (h : Landed x (compare sub w a b) s r) (l : a<2^w) (u : b<2^w) (t : Nat) :
    Probe.detector.fires (run x t) ↔ t=r+97+1152*w+96 ∧ flag sub w a b s := by
  by_cases z : t<r+97
  · rw [iff_false_left (h.waiting t z)]
    omega
  have q := Write.Arithmetic.Pair.alarm (sub:=sub) (w:=w) (a:=a) (b:=b) (s:=s)
    h.ready l u (t-(r+97))
  rw [←run_add,Nat.add_sub_of_le (by omega : r+97≤t)] at q
  exact q.trans (and_congr (by omega) Iff.rfl)

theorem Landed.reuse (h : Landed x (compare sub w a b) s r) (l : n<w)
    (p : passes sub (a.testBit n) (b.testBit n)=true) :
    run x (r+97+(1152*n+718)) (-10)=run x (r+97+(1152*n+576)) (-19) := by
  rw [run_add,run_add x (r+97)]
  exact Write.Arithmetic.Pair.used (v:=[.read]) h.ready l p

theorem Landed.alter (h : Landed x (compare sub w a b) s r) (l : n<w)
    (p : passes sub (a.testBit n) (b.testBit n)=true)
    (u : a<2^w) (v : b<2^w) (d : Bool) (t : Nat) :
    Probe.detector.fires (run (intervene x r n d) t) ↔
      1152*n+718+t=1152*w+96 ∧
      flag sub (w-(n+1)) (a/2^(n+1)) (b/2^(n+1)) ((!d) ^^ sub) := by
  rw [intervene,run_add x (r+97)]
  exact Write.Arithmetic.Pair.edited h.ready l p u v d t

theorem Landed.decides (h : Landed x (compare true w a b) s r) (l : n<w)
    (e : a/2^n=b/2^n) (u : a<2^w) (v : b<2^w) :
    (run x (r+97+(1152*n+718)) (-10)=true ↔ a<b+s.toNat) ∧
    ∀d t, Probe.detector.fires (run (intervene x r n d) t) ↔
      1152*n+718+t=1152*w+96 ∧ d=true := by
  simp only [intervene,run_add x (r+97)]
  exact Write.Arithmetic.Pair.decides h.ready l e u v

theorem Landed.retains (h : Landed x (compare true w a a) s r) (l : n<w) (u : a<2^w) :
    run x (r+97+(1152*n+576)) (-19)=s ∧
    run x (r+97+(1152*n+718)) (-10)=s ∧
    ∀d t, Probe.detector.fires (run (intervene x r n d) t) ↔
      1152*n+718+t=1152*w+96 ∧ d=true := by
  obtain ⟨z,q⟩ := h.decides l rfl u u
  have g := h.reuse l (by unfold passes;cases a.testBit n <;> decide)
  have v : run x (r+97+(1152*n+718)) (-10)=s := by
    cases s <;> simp at z ⊢ <;> exact z
  exact ⟨g.symm.trans v,v,q⟩

end Rule30.LampStop.Borrow.Toggle.Contact
