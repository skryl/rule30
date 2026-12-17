import Rule30.PentaTollSwiftBootSoloRippleTest

/-! A single word can represent both source registers simultaneously
when X+Y is one less than a power of two. The first counter uses the
complemented digits. The second uses the ordinary digits. The final
increment extends the word and the source halts with X still zero. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {x : Row} {w : List Bool} {n : Nat}

def costOne (w : List Bool) := w.length*(remaining w+1)

theorem width (l : n≤remaining w) :
    (digits w n).length=w.length ∧ remaining (digits w n)=remaining w-n ∧
      time w n=w.length*n := by
  induction n with
  | zero => simp [digits,time]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨d,f⟩ := debit (digits w n) (by omega)
    rw [digits,time,d,a,c,Nat.mul_succ]
    exact ⟨rfl,by omega,rfl⟩

theorem shared (h : Active x) (q : x 5=true) (e : w≠[]) (l : n≤remaining w)
    (v : Valid x (code w) (w.length*n)) :
    pending x (code w) (w.length*n)=code (digits w n) ∧
    source (remaining w) (value w) (2*n)=stage (remaining (digits w n)) (value (digits w n)) := by
  obtain ⟨_,a,b⟩ := width l
  rw [←b] at v ⊢
  rw [cycles _ _ _ l,a,count]
  exact ⟨(boundary h q e _ v).2.2,rfl⟩

theorem firstHigh (h : Active x) (q : x 5=true) (e : w≠[])
    (v : Valid x (code w) (costOne w)) :
    ∀i,i<costOne w → (lamp x i=true ↔ i+1=costOne w) := by
  generalize a : remaining w=n
  induction n generalizing x w with
  | zero =>
    have d : costOne w=w.length := by rw [costOne,a,Nat.mul_one]
    rw [d] at v ⊢
    intro i l
    rw [ending (rest:=[]) (w:=w) h e (by simpa using v) i l,q,a]
    simp
  | succ n ih =>
    obtain ⟨s,t⟩ := debit w (by omega)
    have p : remaining (add true w)=n := by omega
    have m : costOne w=w.length+costOne (add true w) := by
      rw [costOne,costOne,p,s,a,Nat.mul_succ];omega
    rw [m] at v ⊢
    obtain ⟨_,_,c⟩ := compose x (code w) w.length (costOne (add true w))
    obtain ⟨u,z⟩ := c.mp v
    obtain ⟨g,r,f,_⟩ := increment h q e u
    rw [f] at z
    have j := ih g r (stays _ e) z p
    intro i l
    by_cases b : i<w.length
    · rw [silent (w:=w) (rest:=[]) h (by simpa using u) (by omega) i b]
      have pos : 0<costOne (add true w) := by
        unfold costOne
        rw [s]
        exact Nat.mul_pos (List.length_pos_iff.mpr e) (by omega)
      simp;omega
    rw [show lamp x i=lamp (state x w.length) (i-w.length) by
      rw [←shift,show w.length+(i-w.length)=i by omega],j _ (by omega)]
    omega

theorem finish (h : Active x) (q : x 5=true) (e : w≠[])
    (v : Valid x (code w) (costOne w)) :
    let d := costOne w
    let out := digits w (remaining w+1)
    pending x (code w) d=code out ∧ out.length=w.length+1 ∧
      source (remaining w) (value w) (2*(remaining w+1))=⟨2,0,value out⟩ ∧
      run x (139074*(d-1)+69541) 3=true ∧
      ∀j,j<d-1 → run x (139074*j+69541) 3=false := by
  dsimp only
  obtain ⟨a,b,c⟩ := width (Nat.le_refl (remaining w))
  have g := firstHigh h q e v
  have p : 0<costOne w := Nat.mul_pos (List.length_pos_iff.mpr e) (by omega)
  have t : time w (remaining w+1)=costOne w := by rw [time,c,a,costOne,Nat.mul_succ]
  have z := (boundary h q e (remaining w+1) (by rw [t];exact v)).2.2
  rw [t] at z
  refine ⟨z,?_,?_,?_,?_⟩
  · rw [digits,grows _ (by omega),a]
  · rw [halt,count,Nat.add_assoc]
  · rw [←when]
    exact (g _ (by omega)).mpr (by omega)
  intro j l
  rw [←when]
  exact Bool.eq_false_iff.mpr (fun u=>by have := (g _ (by omega)).mp u;omega)

def transfer (x : Row) : Prop :=
    pending x (code [false]) 1=code [true] ∧
      source 1 0 2=stage 0 1 ∧ source 1 0 4=⟨2,0,2⟩ ∧
      pending x (code [false]) 2=code [false,true] ∧
      run x 69541 3=false ∧ run x 208615 3=true

theorem firstMove {e : Row} (b : Valid (row false e) (code [false]) 2) :
    transfer (row false e) := by
  have a := start false e
  have c := ((compose _ _ 1 1).2.2.mp b).1
  obtain ⟨d,f⟩ := shared (n:=1) (w:=[false]) a.1 a.2.1 (by decide) (by decide) c
  obtain ⟨k,_,m,r,g⟩ := finish (w:=[false]) a.1 a.2.1 (by decide) b
  exact ⟨d,f,m,k,g 0 (by decide),r⟩

def pins : Row := fun i=>decide (i=8 ∨ i=11)
def twoPairs := [(false,false),(true,false)]
def shortTest := levels (trial 2 false pins) twoPairs

theorem shortTest.transfer (h : shortTest) : transfer (row false pins) :=
  firstMove (check (s:=twoPairs) h (by decide +kernel))

theorem Test.transfer (h : Test) : transfer (row false bar) :=
  firstMove (((compose _ _ 2 4).2.2.mp h.valid).1)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
