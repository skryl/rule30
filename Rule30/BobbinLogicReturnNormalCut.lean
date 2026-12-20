import Rule30.BobbinLogicReturnNormal

/-! A putative constant-cost unary decrement with phase-equivalent
returns forces arbitrarily large representations of every single
input action. A finite distinguishing certificate at any one count
therefore rules it out. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
open Action (act below rep)
open Stack (Same)
open Stack.Countdown
open Energy (mass)
open Branch (sec)
set_option Elab.async false

variable {f : Format} {h : Nat}

theorem contains (a : Counts f h) (i : Nat) :
    ∃w,Same (f.word 0) w ∧ mass (term f h 0 i)≤mass w := by
  let m := 5^h*i
  obtain ⟨v,k,g,_,_,e⟩ := common a (repeatQuiet f h i)
  have t : turns (f.state 0) (h*m)=⟨f.p,below (f.word 0) v⟩ := by
    rw [←k];exact Scale.closes e
  refine ⟨_,g.2.symm,?_⟩
  rw [term,Nat.mul_zero,Nat.zero_add,t,Nat.zero_add,Format.word,Format.word,rep,List.append_nil,
    Action.below.product,Action.below.product,Action.below.product,Action.append]
  have q : act (rep f.u (5^h*i)) (act f.l v)=act f.l v := by
    have w := g.1
    rw [Nat.zero_add,Format.word,Action.append,Action.append] at w
    rw [Format.word,rep,List.append_nil,Action.append] at e
    exact Stack.Countdown.cancel (List.cons.inj (w.trans e.symm)).2
  rw [q,Energy.mass.join,Energy.mass.join,Energy.mass.join]
  omega

theorem unbounded (a : Counts f h) (p : 0<mass f.u) (k : Nat) :
    ∃w,Same (f.word 0) w ∧ k<mass w := by
  obtain ⟨i,b⟩ := escapes a p 0 (5*k+4)
  obtain ⟨w,e,l⟩ := contains a i
  obtain ⟨u,d,z⟩ := compact (term f h 0 i)
  have q := b i (Nat.le_refl _) u d
  exact ⟨w,e,by omega⟩

def raised (f : Format) (n : Nat) : Format := {f with l:=f.l++rep f.u n}

theorem more (f : Format) (n i : Nat) : (raised f n).word i=f.word (n+i) := by
  simp only [Format.word,raised,Action.rep.add,List.append_assoc]

theorem raise (a : Counts f h) (n : Nat) : Counts (raised f n) h := by
  intro i
  simp only [Format.state,more,show n+(i+1)=n+i+1 from rfl]
  exact a (n+i)

theorem every (a : Counts f h) (p : 0<mass f.u) (n k : Nat) :
    ∃w,Same (f.word n) w ∧ k<mass w := by
  have e := unbounded (raise a n) p k
  rwa [more,Nat.add_zero] at e

theorem blocked (p : 0<mass f.u) (n : Nat) (c : Clear (sec (f.word n) 0)) :
    ¬Counts f h := by
  intro a
  obtain ⟨w,e,k⟩ := every a p n (mass (f.word n))
  exact Nat.ne_of_gt k (bound c e)

/-- A check at zero excludes every productive repetition unit,
irrespective of the cursor, the number of sweeps or the cut. -/
theorem allUnits {l r : Tape} (c : Clear (sec (l++r) 0))
    (q : Digit) (u : Tape) (p : 0<mass u) (h : Nat) :
    ¬Counts ⟨q,l,u,r⟩ h := by
  apply blocked p 0
  simpa [Format.word,rep] using c

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
