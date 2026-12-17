import Rule30.PentaTollSwiftBootSoloRippleTotal

/-! Space lower bound for one-word encodings with a complemented
binary first counter. At fixed X, distinct Y values need distinct
widths. This bound applies to this representation only. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple.Total
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

private def exchange (a b i : Nat) := if i=a then b else if i=b then a else i

private theorem back (a b i : Nat) : exchange a b (exchange a b i)=i := by
  unfold exchange
  repeat' split
  all_goals omega

theorem spread (n : Nat) (f : Nat → Nat) (p : ∀i,0<f i)
    (g : ∀i j,f i=f j → i=j) : ∃i,i≤n ∧ n+1≤f i := by
  induction n generalizing f with
  | zero => exact ⟨0,by decide,p 0⟩
  | succ n ih =>
    by_cases a : n+2≤f (n+1)
    · exact ⟨n+1,by omega,a⟩
    let flip := exchange (n+1) (f (n+1))
    have q (i : Nat) : 0<flip (f i) := by
      have := p i
      have := p (n+1)
      unfold flip exchange
      split
      · omega
      split <;> omega
    have r (i j : Nat) (e : flip (f i)=flip (f j)) : i=j := by
      have h := congrArg flip e
      unfold flip at h
      rw [back,back] at h
      exact g i j h
    obtain ⟨i,l,k⟩ := ih (fun t=>flip (f t)) q r
    have b : f i≠f (n+1) := fun h=>by have := g _ _ h;omega
    refine ⟨i,by omega,?_⟩
    change n+1≤flip (f i) at k
    unfold flip exchange at k
    split at k <;> omega

theorem lower (a : Nat) (word : Nat → List Bool) (p : ∀i,word i≠[])
    (x : ∀i,remaining (word i)=a) (g : ∀i j,word i=word j → i=j) (n : Nat) :
    ∃b,b≤n ∧ n+1≤(word b).length := by
  apply spread n (fun i=>(word i).length) (fun i=>List.length_pos_iff.mpr (p i))
  intro i j k
  exact g i j (unique k ((x i).trans (x j).symm))

def pin : Row := fun i=>decide (i=30)
def ordered := [(false,true),(true,false),(true,true),(true,false)]
def test := levels (trial 4 false pin) ordered

theorem test.valid (h : test) : Valid (row false pin) (code (pack 1 0)) 4 :=
  check (s:=ordered) h (by decide +kernel)

theorem test.transfer (h : test) :
    let x := row false pin
    pending x (code (pack 1 0)) 2=code (pack 0 1) ∧
      source 1 0 2=decode (pack 0 1) ∧ source 1 0 4=⟨2,0,2⟩ ∧
      pending x (code (pack 1 0)) 4=code [false,false,true] ∧
      run x 486763 3=true ∧ ∀j,j<3 → run x (139074*j+69541) 3=false := by
  have a := start false pin
  have u := ((compose _ _ 2 2).2.2.mp h.valid).1
  obtain ⟨c,d⟩ := pass (a:=1) (b:=0) (n:=1) a.1 a.2.1 (by decide) u
  obtain ⟨k,_,_,r,g⟩ := finish (w:=pack 1 0) a.1 a.2.1 (by decide) h.valid
  exact ⟨c,d,halt 1 0,k,r,g⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple.Total
