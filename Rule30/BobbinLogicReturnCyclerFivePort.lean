import Rule30.BobbinLogicReturnCyclerFive
import Rule30.BobbinLogicReturnUniformReachJoin

/-!
Prescribe how the control acts on five initial traces. After each
one, the actual residual control must also agree with an arbitrary
new program on every entering trace of a specified finite length.
No promise is made about the spelling of its remaining highs.
-/

namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five
open Branch (Same jump weight sec)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 12000

def Writes (n : Nat) (w x y v : Tape) :=
  act w x=y ∧ Same n (below w x) v

variable {x y v c w : Tape} {n k : Nat}

theorem sectionEq (h : Same k c w) (x : Tape) (l : x.length+n≤k) :
    Same n (below c x) (below w x) := by
  intro s hs
  have t := h.smaller (m:=(x++s).length) (by rw [List.length_append,hs];exact l) _ rfl
  rw [Action.extend,Action.extend,h.smaller (show x.length≤k by omega) x rfl] at t
  exact List.append_cancel_left t

theorem Writes.transfer (a : Writes n w x y v) (e : Same k c w) (l : x.length+n≤k) :
    Writes n c x y v :=
  ⟨(e.smaller (show x.length≤k by omega) x rfl).trans a.1,
    (Branch.sameValid n).trans (sectionEq e x l) a.2⟩

theorem Writes.up {i j : Digit} (g : (send i c).write=j)
    (a : Writes n (sec c i) x y v) : Writes n c (i::x) (j::y) v := by
  refine ⟨?_,a.2⟩
  rw [act,g]
  exact congrArg _ a.1

theorem localControl (n : Nat) (m i j : Digit) (x y v : Tape)
    (l : x.length=y.length) :
    ∃ c, jump c=j-i ∧ weight c=m ∧ Writes n c (i::x) (j::y) v := by
  have r := Drift.realizes x y v l
  have a : Writes n (Drift.convert x y v) x y v :=
    ⟨r.1,by rw [r.2]; exact fun _ _ => rfl⟩
  obtain ⟨c,g,t,f⟩ := Uniform.Reach.one (x.length+n) (j-i) m i (Drift.convert x y v)
  refine ⟨c,g,t,Writes.up ?_ (a.transfer f (Nat.le_refl _))⟩
  rw [Affine.endAt,show Affine.totalOf Affine.jump c=j-i from g]
  exact (show ∀p q : Digit,p+(q-p)=q by decide) i j

def delta (x y : Tape) := y.headD 0-x.headD 0

theorem onePort (n : Nat) (m : Digit) (x y v : Tape) (l : x.length=y.length)
    (a : 0<x.length) :
    ∃ c, jump c=delta x y ∧ weight c=m ∧ Writes n c x y v := by
  cases x with
  | nil => contradiction
  | cons i x =>
    cases y with
    | nil => contradiction
    | cons j y => exact localControl n m i j x y v (Nat.succ.inj l)

/-- The first translation is common. Each branch has at least
one more phase for imposing its own continuation. -/
theorem portsExist (x y v : Digit → Tape) (d : Digit) (n : Digit → Nat)
    (l : ∀i,(x i).length=(y i).length) (a : ∀i,0<(x i).length) :
    ∃ c, ∀ i, Writes (n i) c (i::x i) ((i+d)::y i) (v i) := by
  let s i := delta (x i) (y i)
  let m i := Branch.sum s+s (i-1)-s i
  have u i := onePort (n i) (m i) (x i) (y i) (v i) (l i) (a i)
  let g i := Classical.choose (u i)
  have e i := Classical.choose_spec (u i)
  have t : Branch.shifts g=s := funext (fun i => (e i).1)
  have b : Branch.Compatible g := by
    intro i
    rw [t]
    exact (e i).2.1
  obtain ⟨k,kb⟩ := Uniform.Reach.common (fun i => (x i).length+n i)
  obtain ⟨c,h⟩ := Branch.compile k d g b
  refine ⟨c,fun i => Writes.up ?_ ((e i).2.2.transfer (h.child i) (kb i))⟩
  rw [Affine.endAt,show Affine.totalOf Affine.jump c=d from h.root]

/-- One control serves all five digits and any five successor
controls, with a separate finite accuracy per successor. -/
theorem control (a n : Digit → Nat) (v : Digit → Tape) :
    ∃ c, ∀ r, Writes (n r) c (signal r (a r)) (exit r (a r)) (v r) := by
  let x i := (signal (inverse i) (a (inverse i))).tail
  let y i := (exit (inverse i) (a (inverse i))).tail
  have l (i : Digit) : (x i).length=(y i).length := by
    have e := ports (inverse i) (a (inverse i))
    dsimp only [x,y]
    rw [List.length_tail,List.length_tail,e.2.1,e.2.2.1]
  have p (i : Digit) : 0<(x i).length := by
    have e := ports (inverse i) (a (inverse i))
    dsimp only [x]
    rw [List.length_tail,e.2.1,cost]
    omega
  obtain ⟨c,h⟩ := portsExist x y (fun i => v (inverse i)) 1
    (fun i => n (inverse i)) l p
  refine ⟨c,fun r => ?_⟩
  have t := h (key r)
  dsimp only [x,y] at t
  rw [recover] at t
  have f := (ports r (a r)).2.2.2.2
  rw [←f.1,←f.2] at t
  exact t

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five
