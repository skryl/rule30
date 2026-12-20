import Rule30.LampStopQuintWakeRippleLink

/-!
One site of the running projection is a causal copy of the incoming
arithmetic digit. In a separate control experiment, reversing only
that site replaces the next carry by its complement. This holds for
both values of the retained bit and all eastern tails.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple.Link.Edit
set_option Elab.async false
set_option maxHeartbeats 25000000
set_option maxRecDepth 16000

def word0 (b c : Bool) := Meet.full (Meet.plate 10) b c
def block (b c : Bool) := roll (attach 380 (add (word0 b c))) 110
def changed (b c : Bool) : Band := ⟨(block b c).size,(block b c).data ^^^ 2^230,false⟩
def landing (b c : Bool) := roll (changed b c) 70

private theorem table (b c : Bool) :
    let e := block b c
    let a := landing b c
    230<e.size ∧ e.data.testBit 230=c ∧
    travel 0 0 2 320 (word0 b c)=true ∧
    travel (60+span true (!c)) (add (mark true (!c))) 14 a.size a.data=true := by
  cases b <;> cases c <;> decide +kernel

variable {x : Row} {b c : Bool}

theorem reached (h : Patch x (-60) 320 (word0 b c)) :
    Known (run x 110) (-190) (block b c).size (block b c).data := by
  have q := follow h.left.fit 110
  rw [show (-60:Int)-60-180+↑(110:Nat)= -190 by rfl] at q
  exact q.1

theorem pin (h : Patch x (-60) 320 (word0 b c)) : run x 110 40=c :=
  ((reached h) 230 (table b c).1).trans (table b c).2.1

private theorem swap {n w : Nat} (h : Known x (-190) n w) :
    Fits (flip x 40) (-190) ⟨n,w ^^^ 2^230,false⟩ := by
  refine ⟨?_,by simp⟩
  intro i l
  change flip x 40 (-190+↑i)=(w ^^^ 2^230).testBit i
  rw [flip,h i l,Nat.testBit_xor,Nat.testBit_two_pow]
  have q : 40= -190+(↑i:Int) ↔ 230=i := by omega
  simp only [q]

theorem flipped (h : Patch x (-60) 320 (word0 b c)) :
    Fits (flip (run x 110) 40) (-190) (changed b c) :=
  swap (reached h)

theorem closes (h : Patch x (-60) 320 (word0 b c)) :
    Patch (run (flip (run x 110) 40) 70) (-120) (landing b c).size (landing b c).data := by
  have q := follow (flipped h) 70
  rw [show (-190:Int)+↑(70:Nat)= -120 by rfl] at q
  refine ⟨?_,q.1⟩
  have u := (h.travel (table b c).2.2.1).1
  rw [show 90*2=110+70 by rfl,run_add,show -60-(30:Int)*↑(2:Nat)= -120 by rfl] at u
  have g : ∀z<40,flip (run x 110) 40 z=run x 110 z := by
    intro z l
    rw [flip,decide_eq_false (by omega),Bool.xor_false]
  intro n k l
  rw [sameWest 40 g _ _ (by omega)]
  exact u n k l

theorem exit (h : Patch x (-60) 320 (word0 b c)) :
    Pair (run (flip (run x 110) 40) 1330) (-480) true (!c) := by
  have e := Meet.rise ((closes h).travel (table b c).2.2.2)
  rw [show 90*14=1260 by rfl,←run_add,show 70+1260=1330 by rfl,
    show -120-(30:Int)*↑(14:Nat)+60= -480 by rfl] at e
  exact e

end Rule30.LampStop.Quint.Wake.Ripple.Link.Edit
