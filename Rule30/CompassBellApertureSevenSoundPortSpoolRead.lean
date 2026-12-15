import Rule30.CompassBellApertureSevenSoundPortSpoolPins

/-! A unique spatial tape at every command. Its recovery can use
distance from the fixed origin. The local cursor and the detector do not. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Stride (lane rail)

def view (x : Row) (b : Int) (d : Nat) :=
  let a := lockBit x (b+lane d)
  let k := if a then d else d/2
  tape (mode x b) (b.toNat/533) k a

def Reads (x : Row) (b : Int) (w : List Bool) :=
  ∃d, (∀j<d, marker x (b+lane j)=false) ∧ marker x (b+lane d)=true ∧ view x b d=w

structure Correct (x : Row) (b : Int) (c : CTS.Config program) : Prop where
  phase : tag (mode x b)=c.phase
  symbol : c.tape.head?=(if empty x b then none else some (head x b))
  write : output x b=(if c.tape.headD false then program.rules c.phase else [])
  all : Reads x b c.tape

variable {x : Row} {b : Int} {i k : Nat} {q : Q} {a : Bool} {c : CTS.Config program}

theorem Reads.unique {w z : List Bool} (e : Reads x b w) (h : Reads x b z) : w=z := by
  obtain ⟨j,g,r,rfl⟩ := e
  obtain ⟨l,f,s,rfl⟩ := h
  have u : ¬j<l := fun y=>Bool.false_ne_true ((f j y).symm.trans r)
  have v : ¬l<j := fun y=>Bool.false_ne_true ((g l y).symm.trans s)
  rw [show j=l by omega]

theorem Correct.halted (h : Correct x b c) : empty x b=true ↔ CTS.halted c := by
  rw [CTS.halted]
  have z := h.symbol
  cases e : empty x b <;> cases l : c.tape <;> simp [l,e] at z ⊢

theorem Frame.mode (h : Frame x q i k a) : Spool.mode x (lane i)=q := by
  cases k
  · exact h.last.m
  exact h.initial.m

theorem Frame.reads (h : Frame x q i k a) :
    Reads x (lane i) (state q i k a).tape := by
  have u := h.tip.pins
  refine ⟨rail k a,?_,u.r,?_⟩
  · intro j l
    obtain ⟨f,w⟩ := h.before l
    exact (fromBits (f:=false) (a:=false) f w (by cases q <;> decide +kernel)).r
  have r : (if a then rail k a else rail k a/2)=k := by
    cases a <;> simp [rail]
  have d : (lane i).toNat/533=i := by unfold lane;omega
  simp only [view,u.l rfl,r,d,h.mode,state]

theorem Frame.fields (h : Frame x q i k a) :
    let c := state q i k a
    c.tape.head?=(if empty x (lane i) then none else some (head x (lane i))) ∧
    output x (lane i)=(if c.tape.headD false then program.rules c.phase else []) := by
  cases k with
  | zero =>
    have p := h.last
    simp only [output,pair,p.e,p.h,p.u]
    cases a with
    | false =>
      have e := h.valid rfl rfl
      subst q
      exact ⟨rfl,rfl⟩
    | true =>
      have l := h.live rfl rfl
      cases i
      · omega
      cases q <;> exact ⟨rfl,rfl⟩
  | succ k =>
    have p := h.initial
    simp only [output,pair,p.e,p.h,p.u]
    cases q <;> cases a <;>
      simp only [state,tape,show 2*(k+1)=2*k+1+1 by omega,stack,List.cons_append,
        List.head?,List.headD] <;> exact ⟨rfl,rfl⟩

theorem Frame.correct (h : Frame x q i k a) : Correct x (lane i) (state q i k a) :=
  ⟨by rw [h.mode];rfl,h.fields.1,h.fields.2,h.reads⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
