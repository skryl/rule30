import Rule30.DoubleRelayMassRound

/-!
One intervention does not disturb the three eastward locating fronts.
The same single-row reader therefore recovers the alternate course
at every tick through the last source instruction.
-/
namespace Rule30.Two.RelayMass
open RelayDigit (Job work slots extent locate size tag horizon)
open RelayRadix (Digit spin)
open Choice.Index (last)

private theorem behind (z : Row) (i : Int) (t : Nat) :
    ∀ j : Int, i+t<j → run (Recurrent.toggle z i) t j=run z t j := by
  induction t with
  | zero =>
    intro j l
    rw [run,run,Recurrent.toggle,if_neg (by omega)]
  | succ t ih =>
    intro j l
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem sameLast {x y : Row} {p : Nat} (b : Nat)
    (q : ∀ i : Nat, p≤i → y i=x i) (h : p≤last x b) : last y b=last x b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have bound (b : Nat) : last x b≤b := by
      induction b with
      | zero => exact Nat.le_refl _
      | succ b ih => rw [last];split <;> omega
    have e := q (b+1) (Nat.le_trans h (bound _))
    rw [last,last,e]
    rw [last] at h
    split
    · rfl
    rename_i f;rw [if_neg f] at h;exact ih h

private theorem sameLocation {x y : Row} {m w t b : Nat}
    (v : locate x b=(m,w,t)) (l : 0<w) (g : 0<t) (r : 0<m)
    (q : ∀ i : Nat, 6*m+8+t≤i → y i=x i) : locate y b=(m,w,t) := by
  let e := last x b
  let h := last x (e/2)
  let f := last x (h/2)
  have a : (h-f-16)/12=m := congrArg Prod.fst v
  have s : e-h-36*m-48=w := by
    rw [← a];exact congrArg (fun z => z.2.1) v
  have u : f-6*m-8=t := by
    rw [← a];exact congrArg (fun z => z.2.2) v
  have g1 := sameLast b q (show 6*m+8+t≤e by omega)
  have g2 := sameLast (e/2) q (show 6*m+8+t≤h by omega)
  have g3 := sameLast (h/2) q (show 6*m+8+t≤f by omega)
  rw [locate,g1,g2,g3]
  exact v

private theorem skip (x y d t : Nat) (z : Row) (a : Digit) :
    currentAt z d (.load x y) (130*y+t)=currentAt z d (.load (x+y) 0) t ∧
    expected (.load x y) a (130*y+t)=expected (.load (x+y) 0) a t := by
  induction y generalizing x with
  | zero => simp
  | succ y ih =>
    have e : (Job.load x (y+1)).done=false ∧ (Job.load x (y+1)).duration≤130*(y+1)+t :=
      ⟨by cases x <;> rfl,by change 130≤_;omega⟩
    rw [currentAt,expected,dif_pos e,dif_pos e,show (Job.load x (y+1)).duration=130 from rfl,
      show 130*(y+1)+t-130=130*y+t by omega,show x+(y+1)=x+1+y by omega]
    exact ih (x+1)

def padding (w : Nat) := RelayDigit.pad (RelayDigit.train tape (work w))

def edited (w : Nat) (c : Bool) :=
  Recurrent.toggle (run (row w (true,c)) (testTime w)) (site w (padding w))

theorem exactEdited {w t b : Nat} (c : Bool) (l : 0<w)
    (h : testTime w+t≤horizon w) (f : tag (size tape w) w+(testTime w+t)≤b) :
    current (run (edited w c) t) b=current (run (row w (true,!c)) (testTime w+t)) b := by
  have g : locate (run (row w (true,c)) (testTime w+t)) b=(size tape w,w,testTime w+t) := by
    rw [row,RelayDigit.installed];exact RelayDigit.geometry _ _ _ h f
  have a : 0<size tape w := by unfold size extent;omega
  have e : locate (run (edited w c) t) b=(size tape w,w,testTime w+t) := by
    apply sameLocation g l (by unfold testTime;omega) a
    intro i r
    rw [run_add]
    apply behind
    have b := RelayDigit.loadLaw tape (true,c) 0 w (by omega)
    rw [Nat.zero_add] at b
    have v := RelayDigit.loadLaw tape (true,c) w 0 (by omega)
    simp only [Nat.add_zero] at v
    unfold site RelayDigit.center padding size extent testTime work at *
    omega
  rw [exact _ _ h f,current,e]
  dsimp only
  rw [show size tape w-10*slots (work w)-106=padding w by unfold size extent padding;omega]
  have p := skip 0 w (padding w) t (run (edited w c) t) (true,!c)
  rw [Nat.zero_add] at p
  rw [work,testTime,p.1,p.2]
  have r : Branch w (padding w) (true,!c) (edited w c) := (branch (installed _ _) l).flip
  obtain ⟨x,r,u⟩ := r.active
  rw [u];exact exactAt r t

end Rule30.Two.RelayMass
