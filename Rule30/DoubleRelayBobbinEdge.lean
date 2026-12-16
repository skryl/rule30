import Rule30.DoubleRelayBobbinEightTap

/-! At phase zero the moving Queue emits a square pulse whose two halves
each last exactly the current count in eight-command units. A reader can
detect each turn by keeping the preceding phase-zero bit. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false

def Trace (n : Nat) (x : Nat → Bool) :=
  ∀t,∃u,Visit n t u ∧ x t=sample n t u

def signal (n t : Nat) := (queue grow n t).head?.getD false

theorem present (n : Nat) (h : 0<n) : Trace n (signal n) := by
  intro t
  have good : queue grow n t≠[] := fun e => forever n h ⟨t,e⟩
  obtain ⟨u,_,v⟩ := real good
  refine ⟨u,v,?_⟩
  rw [Bool.eq_iff_iff,sampled v,signal]
  cases (queue grow n t).head? <;> simp

theorem exactSignal {n : Nat} {x : Nat → Bool} (e : Trace n x) : x=signal n := by
  funext t
  obtain ⟨u,v,g⟩ := e t
  rw [g,Bool.eq_iff_iff,sampled v,signal]
  cases (queue grow n t).head? <;> simp

private theorem onHead (i : Fin 8) (w a z : Word) (t : Nat) (b : Bool)
    (l : a.length=t) (h : w=a++b::z) :
    (iterateSource CTS.next (state grow i w) t).tape.head?.getD false=b := by
  subst t w
  have e := Code.passBy (p:=program grow) i a (b::z)
  rw [state,e]
  rfl

private theorem part (w : Word) (m n : Nat) : copies w (m+n)=copies w m++copies w n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

private theorem partP (n j : Nat) (l : j<n) :
    ∃a z : Word,a.length=8*j ∧ input n=a++true::z := by
  have u : input n=input j++input (n-j-1+1) := by
    rw [←input.append,show j+(n-j-1+1)=n by omega]
  exact ⟨_,_,input.length j,u⟩

private theorem partW (n j : Nat) (l : j<n) :
    ∃a z : Word,a.length=4*j ∧ copies W n=a++false::z := by
  have u : copies W n=copies W j++copies W (n-j-1+1) := by
    rw [←part,show j+(n-j-1+1)=n by omega]
  exact ⟨_,_,copies.length W j,u⟩

private theorem pair (n : Nat) : choice (n+2)=U++V++choice n := by
  rw [choice,show (n+2)/2=n/2+1 by omega,Nat.add_mod_right,copies,choice,List.append_assoc]

private theorem partC (n j : Nat) (l : j<n) :
    ∃a z : Word,a.length=4*j ∧ choice n=a++false::z := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have : j=0 := by omega
      subst j
      exact ⟨[],[false,true,false],rfl,rfl⟩
    | a+2 =>
      rw [pair]
      match j with
      | 0 => exact ⟨[],_,rfl,rfl⟩
      | 1 => exact ⟨U,_,rfl,rfl⟩
      | j+2 =>
        obtain ⟨x,y,e,g⟩ := ih a (by omega) j (by omega)
        refine ⟨U++V++x,y,?_,?_⟩
        · rw [List.length_append,e,show (U++V).length=8 from rfl]
          omega
        simp only [g,List.append_assoc]

theorem wave (n d : Nat) (l : d<16*n) (a : d%8=0) :
    signal n d=decide (d<8*n) := by
  change (iterateSource CTS.next (start grow n) d).tape.head?.getD false=_
  by_cases e : d<8*n
  · obtain ⟨x,y,f,g⟩ := partP n (d/8) (by omega)
    rw [decide_eq_true e]
    exact onHead 0 _ _ _ _ _ (by rw [f];omega) g
  rw [decide_eq_false e]
  by_cases u : d<12*n
  · obtain ⟨x,y,f,g⟩ := partW n ((d-8*n)/4) (by omega)
    rw [show d=8*n+(d-8*n) by omega,Code.plus,firstAt]
    exact onHead _ _ _ _ _ _ (by rw [f];omega) g
  obtain ⟨x,y,f,g⟩ := partC n ((d-12*n)/4) (by omega)
  rw [show d=12*n+(d-12*n) by omega,Code.plus,secondAt]
  exact onHead _ _ _ _ _ _ (by rw [f];omega) g

theorem block {n : Nat} {x : Nat → Bool} (g : Trace n x) (k d : Nat)
    (l : d<16*value grow n k) (a : d%8=0) :
    x (clock grow n k+d)=decide (d<8*value grow n k) := by
  rw [exactSignal g,signal,shiftQueue]
  exact wave _ _ l a

end Rule30.DoubleRelay.Bobbin.Eight.Edge
