import Rule30.DoubleRelayReelCarousel

/-!
A variant gate with the same total cost. The generated Rule 110 result
itself is a replaceable cell when the two carried operands are 11.
Ordinary inputs require no diagnostic replacements.
-/
namespace Rule30.DoubleRelay.Reel.Handoff.Result
open HiddenTile.Holly ForwardLoom.Carousel
open Recurrent (frame frame_add)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxRecDepth 6000

def front := keys "0200010010120000200"
def back := keys "21100100000000"
def after := load back (wire.load Three.west)
def before := load front (load [0] after)
def program := load pass (load pass (load pass before))
def prior (a b c : Bool) := apply front (entry (bits a b c))
def current (a b c : Bool) := act 0 (prior a b c)
def send (x : Row) := wire.turn (frame x 28)

structure Contact (x : Row) (a b c : Bool) : Prop where
  data : Held x after (current a b c)
  active : b=true → c=true → Has x 0 10 (shell (rule a b c))

variable {x : Row} {a b c : Bool}

theorem frontCost : cost front=37 := by decide +kernel
theorem backCost : cost back=28 := by decide +kernel

private theorem pins (a b c : Bool) :
    let z := current a b c
    7<width z ∧ (data z).testBit 5=(!b) ∧ (data z).testBit 6=(!c) ∧
      (data z).testBit 7=rule a b c := by decide +revert +kernel

private theorem sensitive (a : Bool) :
    prior a true true=(if a then 2 else 8) ∧ current a true true=(if a then 3 else 0) :=
  by decide +revert +kernel

private theorem routes (a b c : Bool) :
    apply back (current a b c)=phase a b c := by decide +revert +kernel

theorem solve (h : Packet x before (bits a b c)) : Contact (frame x 38) a b c := by
  unfold before at h
  have p := Held.step h
  rw [frontCost] at p
  change Held _ _ (prior a b c) at p
  have q := Held.step (a:=[0]) p
  change Held (frame (frame x 37) 1) after (current a b c) at q
  rw [show 38=37+1 from rfl,frame_add]
  refine ⟨q,?_⟩
  rintro rfl rfl
  rw [(sensitive a).1] at p
  rw [(sensitive a).2] at q
  cases a
  · exact extend p
  · exact q.word

theorem actual (h : Packet x program (bits a b c)) : Contact (frame x 1763) a b c := by
  unfold program at h
  rw [show 1763=575+575+575+38 by decide,frame_add,frame_add,frame_add]
  exact solve (rotateBit (rotateBit (rotateBit h)))

def trial (x : Row) (b c u v w : Bool) :=
  frame (choose (choose (choose x b c u) c u v) u v w) 38

theorem replaceAll (h : Packet x program (bits a b c)) (u v w : Bool) :
    Contact (trial x b c u v w) u v w := by
  unfold program at h
  exact solve (writeBit (writeBit (writeBit h u) v) w)

theorem ordinary (h : Packet x program (bits a b c)) :
    trial x b c a b c=frame x 1763 := by
  unfold program at h
  rw [trial,unchanged h,unchanged (rotateBit h),unchanged (rotateBit (rotateBit h)),
    ← frame_add,← frame_add,← frame_add]

theorem Contact.read (h : Contact x a b c) :
    x 5=(!b) ∧ x 6=(!c) ∧ x 7=rule a b c := by
  obtain ⟨l,u,v,w⟩ := pins a b c
  exact ⟨(h.data.word 5 (by omega)).symm.trans u,
    (h.data.word 6 (by omega)).symm.trans v,(h.data.word 7 l).symm.trans w⟩

theorem Contact.write (h : Contact x a true true) (v : Bool) :
    Contact (ForwardLoom.Carousel.set x v) (!v) true true := by
  have p : Has (ForwardLoom.Carousel.set x v) 0 10 (shell v) := by
    intro i hi
    have z : ∀u w : Bool,∀j : Fin 10,(shell w).testBit j.val=
        if j.val=7 then w else (shell u).testBit j.val := by decide +kernel
    have e := z (rule a true true) v ⟨i,hi⟩
    simp only at e
    simp only [e,h.active rfl rfl i hi,ForwardLoom.Carousel.set,show (0:Int)+↑i=7 ↔ i=7 by omega]
  have e (v : Bool) : rule (!v) true true=v := by decide +revert +kernel
  refine ⟨⟨fun i hi => ?_,?_⟩,?_⟩
  · rw [ForwardLoom.Carousel.set,if_neg (by omega),h.data.base i hi]
  · rw [(sensitive _).2]
    cases v
    · exact p
    · exact p.replace (by decide) (by decide)
  · rw [e]
    exact fun _ _ => p

theorem Contact.land (h : Contact x a b c) :
    Three.Live (send x) (output a b c) := by
  have r := Held.step (a:=back) h.data
  rw [backCost,routes] at r
  exact landed r

theorem Contact.changed (h : Contact x a true true) (v : Bool) (k : Nat) :
    Three.read (Three.frame (send (ForwardLoom.Carousel.set x v)) k)=Three.states (true,true,v) k := by
  have u := ((h.write v).land.again k).here.read
  have e (v : Bool) : output (!v) true true=(true,true,v) := by decide +revert +kernel
  rwa [e] at u

theorem Contact.only (h : Contact x a true true) (i : Int) :
    ForwardLoom.Carousel.set x (!rule a true true) i≠x i ↔ i=7 := by
  rw [ForwardLoom.Carousel.set]
  by_cases e : i=7
  · subst i
    simp [h.read.2.2]
  · simp [e]

theorem Contact.right (h : Contact x a true true) (v : Bool) (k : Nat) :
    Three.frame (send (ForwardLoom.Carousel.set x v)) k 10=v := by
  have e := congrArg (fun z : Three.State => z.2.2) (h.changed v k)
  have f (s : Three.State) (j : Nat) : (Three.states s j).2.2=s.2.2 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Three.states]
      generalize Three.states s j=q at ih ⊢
      obtain ⟨d,e,f⟩ := q
      rw [Three.formula]
      exact ih
  exact e.trans (f _ _)

end Rule30.DoubleRelay.Reel.Handoff.Result
