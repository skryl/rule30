import Rule30.BobbinLogicTailResonanceAdd

/-! The input layout is fixed. Changing the multiplicity of 32
alone both sets the clock and supplies the second operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
open Action (rep)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def unit : Tape := [3,2]
def sourceWord (x m : Nat) := raw x (rep unit m)

structure Test where
  copies : Nat
  digit : Nat
  delay : Nat
  factor : Digit
  bias : Digit

def Test.input (a : Test) (x z : Nat) := sourceWord x (a.copies*(5*z+a.digit))
def Test.matches (a : Test) (x z : Nat) :=
  decide (phase x+phase z*a.factor+a.bias=0)

def Test.check (a : Test) (y : Tape) :=
  let d := Exact.sendFast 0 y
  let u := Exact.sendFast 4 (rep y a.digit)
  Exact.passes 4 a.delay (rep unit a.copies) y &&
  (phase a.digit*d.write==2) &&
  (phase d.ones.length==a.factor) &&
  (1+(Exact.sendFast 0 u.ones).write+phase ((a.delay+1)/3)+angle (marker (a.delay+1))==a.bias)

theorem passes {u v : Tape} {n : Nat} (e : Exact.passes 4 n u v=true) :
    quiet u n ∧ rest u n=v := by
  induction n generalizing u with
  | zero =>
    simp only [Exact.passes,beq_iff_eq] at e
    exact ⟨rfl,e⟩
  | succ n ih =>
    have a := (Exact.passes.cons ..).mp e
    have b := ih a.2
    rw [quiet,rest,Drift.flat,List.replicate_succ,Action.act,a.1,Action.below]
    exact ⟨congrArg (List.cons 4) b.1,b.2⟩

theorem verified {a : Test} {y : Tape} (e : a.check y=true) (x z : Nat) :
    let w := a.input x z
    (line source w (stamp w (a.delay+4))).head?=some (a.matches x z) := by
  simp only [Test.check,Bool.and_eq_true,beq_iff_eq,Exact.sendFast.eq] at e
  obtain ⟨⟨⟨quiet0,d⟩,f⟩,b⟩ := e
  obtain ⟨h,g⟩ := passes quiet0
  have fire : phase a.digit*delta (rep unit a.copies) a.delay=2 := by rw [delta,g];exact d
  have eq : a.input x z=raw x (cluster (rep unit a.copies) z a.digit) := by
    rw [Test.input,sourceWord,cluster,rep.mul]
  dsimp only
  rw [eq,bit _ _ _ h fire,gain,offset,residue,g,Test.matches]
  unfold weight charge
  rw [f,b]

def direct : Test := ⟨1,2,0,1,3⟩
def masked : Test := ⟨5,2,1,0,1⟩
def doubled : Test := ⟨25,4,4,2,0⟩

theorem early (x z : Nat) :
    let w := sourceWord x (5*z+2)
    (line source w (stamp w 4)).head?=some (decide (phase x+phase z+3=0)) := by
  have h := verified (a:=direct) (y:=unit) (by decide +kernel) x z
  simp only [Test.input,direct,Nat.one_mul,Test.matches,
    show ∀i : Digit,i*1=i by decide] at h
  exact h

theorem masking (x z : Nat) :
    let w := sourceWord x (25*z+10)
    (line source w (stamp w 5)).head?=some (decide (phase x+1=0)) := by
  have h := verified (a:=masked) (y:=[1,2,3,4,0]) (by decide +kernel) x z
  simp only [Test.input,masked,Test.matches,show 5*(5*z+2)=25*z+10 by omega,
    show ∀i : Digit,i*0=0 by decide,show ∀i : Digit,i+0=i by decide] at h
  exact h

theorem doubling (x z : Nat) :
    let w := sourceWord x (125*z+100)
    (line source w (stamp w 8)).head?=some (decide (phase x+phase z*2=0)) := by
  have h := verified (a:=doubled)
    (y:=[1,1,2,4,4,1,0,2,3,4,0,2,3,0,1,3,4,1,2,1,0,1,4,1,0]) (by decide +kernel) x z
  simp only [Test.input,doubled,Test.matches,show 25*(5*z+4)=125*z+100 by omega,
    show ∀i : Digit,i+0=i by decide] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
