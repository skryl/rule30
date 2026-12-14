import Rule30.QuickLibraryPulseMemory

/-!
Two literal writable bits and a memory-dependent control. A set
instruction changes the control and leaves the same higher result
for either choice. A load does the same for both first bits at once.
A hold latches a high control and otherwise consults the memory.
-/
namespace Rule30.Quick.Seven.Library.Pulse
open Packet Plan.Packed
open Rotor.Front.Pair.Compass.Port.Wake.Archive (shift_run)

private def blank : Watched.Control.Rail := fun _ => false

private theorem known (o : Op) (w : Nat) {m e : Nat}
    (h : Steer.Cone.test 11 o.code 11 m=true)
    (i : Nat) (hi : i<m) (ei : (evolve o.code 11).testBit i=e.testBit i) :
    (o.next w).testBit i=e.testBit i := by
  have q := (seed_left (o.emit blank) w).issued
  have u := Steer.Cone.sound q h i hi
  rw [ei] at u
  have v := q.word (seed_data _ _) i
  exact v.symm.trans u.symm

theorem load (b d : Bool) (w : Nat) :
    ((Op.load b d).next w).testBit 0=b ∧ ((Op.load b d).next w).testBit 1=d := by
  let a := b.toNat + 2*d.toNat
  have h : Steer.Cone.test 11 (Op.load b d).code 11 2=true := by
    cases b <;> cases d <;> decide +kernel
  have u := known (.load b d) w (e:=a) h 0 (by decide) (by unfold a;cases b <;> cases d <;> decide)
  have v := known (.load b d) w (e:=a) h 1 (by decide) (by unfold a;cases b <;> cases d <;> decide)
  rw [u,v]
  unfold a
  cases b <;> cases d <;> decide

theorem set (b : Bool) (w : Nat) : ((Op.set b).next w).testBit 0=b := by
  have h : Steer.Cone.test 11 (Op.set b).code 11 1=true := by cases b <;> decide +kernel
  have u := known (.set b) w (e:=b.toNat) h 0 (by decide) (by cases b <;> decide)
  rw [u]
  cases b <;> decide

theorem set_rest (w : Nat) : (Op.set false).next w >>> 1=(Op.set true).next w >>> 1 :=
  (same_control (a:=.set false) (b:=.set true) (by decide) w).1

private theorem same (a t : Nat) : evolve a t=Rotor.Front.evolve a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [evolve,ih,Rotor.Front.evolve];rfl

theorem load_rest (b d b' d' : Bool) (w : Nat) :
    (Op.load b d).next w >>> 2=(Op.load b' d').next w >>> 2 := by
  have e : (Op.load b d).code >>> 2=(Op.load b' d').code >>> 2 := by
    cases b <;> cases d <;> cases b' <;> cases d' <;> decide
  rw [Op.next,Op.next,same,same,shift_run,shift_run]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun x : Nat => x.testBit i) e
  simp only [Nat.testBit_shiftRight] at h
  simp only [Nat.testBit_shiftRight,join,Nat.testBit_or,Nat.testBit_and,h]

theorem check_clear {w : Nat} (b : w.testBit 0=true) :
    (Op.check.next w).testBit 0=false := by
  let x := seed (Op.check.emit blank) w
  have q : Issued x .check := (seed_left _ _).issued
  have v : Has x (-11+↑(11:Nat)) 1 1 := by
    intro i hi
    rw [show i=0 by omega]
    exact b.symm.trans (seed_data _ _ 0).symm
  have h := Steer.Cone.sound (q.append v) (t:=11) (m:=1) (by decide +kernel)
  have l := q.word (seed_data _ _) 0
  exact l.symm.trans (h 0 (by decide)).symm

/-- Memory starts at site one. Only nine of its bits can change this test. -/
def sense (y : Nat) := (Op.check.next (y <<< 1)).testBit 0

theorem prefix_bit {w n a m : Nat} (o : Op) (eq : w%2^n=a)
    (ok : Steer.Cone.test (11+n) (join 1 11 o.code a) 11 m=true)
    (i : Nat) (lt : i<m) :
    (o.next w).testBit i=(o.next a).testBit i := by
  let x := seed (o.emit blank) w
  have q : Issued x o := (seed_left _ _).issued
  have rest : Has x (-11+↑(11:Nat)) n a := by
    intro i hi
    rw [←eq,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact (seed_data _ _ _).symm
  have fixed := Steer.Cone.sound (q.append rest) ok i lt
  exact (q.word (seed_data _ _) i).symm.trans fixed.symm

set_option maxHeartbeats 4000000 in
private theorem nine : ∀ v : Fin 512,
    Steer.Cone.test 21 (join 1 11 Op.check.code (v.val <<< 1)) 11 1=true := by
  decide +kernel

theorem sense_low (w : Nat) : sense w=sense (w%512) := by
  have eq : (w <<< 1)%2^10=(w%512) <<< 1 := by
    simp [Nat.shiftLeft_eq]
    omega
  exact prefix_bit Op.check eq (nine ⟨w%512,by omega⟩) 0 (by decide)

theorem check (w : Nat) :
    (Op.check.next w).testBit 0=(!w.testBit 0 && sense (w >>> 1)) := by
  cases b : w.testBit 0 with
  | true => rw [check_clear b];rfl
  | false =>
    have e : w >>> 1 <<< 1=w := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [b,Nat.testBit_shiftLeft]
      | succ i => simp [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,show 1+i=i+1 by omega]
    rw [sense,e]
    rfl

theorem polarity (w : Nat) :
    Op.hold.next w >>> 1=Op.check.next w >>> 1 ∧
    (Op.hold.next w).testBit 0=(!(Op.check.next w).testBit 0) := by
  obtain ⟨a,h⟩ := same_control (a:=.hold) (b:=.check) (by decide) w
  refine ⟨a,?_⟩
  change (_ ^^ _)=true at h
  exact (show ∀ a b : Bool, (a ^^ b)=true → a=(!b) by decide) _ _ h

theorem hold (w : Nat) :
    (Op.hold.next w).testBit 0=(w.testBit 0 || !sense (w >>> 1)) := by
  rw [(polarity w).2,check]
  cases w.testBit 0 <;> rfl

theorem latched (p : Program) (w n : Nat) (h : (word p w n).testBit 0=true)
    (rest : ∀ k≥n, p k=.hold) (m : Nat) :
    run (start p w) (11*(n+m)) 0=true := by
  rw [show (0:Int)=↑(0:Nat) by rfl,read]
  induction m with
  | zero => exact h
  | succ m ih => rw [←Nat.add_assoc,word,rest _ (by omega),hold,ih];rfl

end Rule30.Quick.Seven.Library.Pulse
