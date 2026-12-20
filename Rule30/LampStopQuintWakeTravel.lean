import Rule30.LampStopQuintWakePair

/-!
Verify a transient from one finite patch to another, retaining the
unbounded western stock and leaving the eastern tail unconstrained.
-/
namespace Rule30.LampStop.Quint.Wake
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def neighborhood (n w : Nat) : Band := roll (attach n w) 90

def travel (m v : Nat) : Nat → Nat → Nat → Bool
  | 0,n,w => accepts ⟨n,w,false⟩ m v
  | k+1,n,w =>
    let u := neighborhood n w
    accepts u 60 tile && travel m v k (u.size-60) (u.data >>> 60)

variable {x : Row} {j : Int} {n w m v k : Nat}

theorem Patch.travel (h : Patch x j n w) (e : Wake.travel m v k n w=true) :
    Patch (run x (90*k)) (j-30*k) m v := by
  induction k generalizing x j n w with
  | zero => simpa [run] using h.reduce e
  | succ k ih =>
    rw [Wake.travel,Bool.and_eq_true] at e
    have a := recover (t:=90) h.fit e.1
    let u := neighborhood n w
    have r : Patch (run x 90) (j-30) (u.size-60) (u.data >>> 60) := by
      constructor
      · intro q
        cases q with
        | zero =>
          rw [show j-180+↑(90:Nat)=j-30-60*(↑(0:Nat)+1) by omega] at a
          exact a
        | succ q => exact h.1.rest q
      intro i l
      have c : 60+i<u.size := by omega
      rw [Nat.testBit_shiftRight,show j-30+↑i=j-180+↑(90:Nat)+↑(60+i:Nat) by omega]
      exact (follow h.fit 90).1 _ c
    rw [show 90*(k+1)=90+90*k by omega,run_add,
      show j-30*↑(k+1:Nat)=j-30-30*↑k by omega]
    exact ih r e.2

/-- Control experiments replace one site, with all others left untouched. -/
def flip (x : Row) (j : Int) : Row := fun z => x z ^^ decide (j=z)
def set (x : Row) (j : Int) (b : Bool) : Row := fun z => if j=z then b else x z

theorem Patch.flip (h : Patch x j n w) (a : Nat) :
    Patch (Wake.flip x (j+a)) j n (w ^^^ 2^a) := by
  constructor
  · intro q i l
    rw [Wake.flip,decide_eq_false (by omega),Bool.xor_false,h.1 q i l]
  intro i l
  rw [Wake.flip,h.2 i l,Nat.testBit_xor,Nat.testBit_two_pow]
  simp;omega

theorem set_eq (x : Row) (j : Int) (a : Bool) :
    set x j a=if x j=a then x else flip x j := by
  funext q
  by_cases e : j=q
  · subst q
    cases h : x j <;> cases a <;> simp [set,flip,h]
  simp [set,flip,e]
  split <;> simp [flip,e]

end Rule30.LampStop.Quint.Wake
