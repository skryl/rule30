import Rule30.DoubleRelayCarryReturn

/-!
A stored zero result changes the direction of the B update. Once
B is back at zero the physical C debit runs again. The stationary
two-register decoder is used at all five command rows, including
all choices of the two later test levels.
-/
namespace Rule30.Double.Relay.Carry
open Rotor.Front.Pair.Compass Ruler

def stored (x : Row) := decide (signal x=2) && x 26

def parityC (x : Row) (e : Int) (p : Fin 16) :=
  let i := date e
  if 0≤i ∧ i≤4 then x 18
  else frame x (Mask.delay unmasked p) (position i) ^^ !Pair.history x e

def decode (x : Row) (e : Int) : Config :=
  let i := date e
  let q := (state (Pair.history x e) i).reg
  let r := if 0≤i ∧ i≤4 then {q with b:=amountB x,c:=Pair.amount x} else q
  ⟨r,stored x⟩

variable (a : Bool) (i : Int)

private theorem c_only : (state a i).reg.tag=2 ↔ i=2 := by
  by_cases p : i<0
  · have u := past a i p
    rw [(State.tag_eq_zero _).mpr ⟨by omega,by omega⟩]
    omega
  by_cases f : 4≤i
  · have u := future a i f
    rw [(State.tag_eq_zero _).mpr ⟨by omega,by omega⟩]
    omega
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;>
    cases a <;> decide

theorem control : stored (row a i)=(state a i).memory := by
  rw [Bool.eq_iff_iff,stored,Bool.and_eq_true,decide_eq_true_eq,(report a i).1,c_only,memory]
  by_cases p : i=2
  · subst i
    rw [row,show (64:Int)*2=↑(128:Nat) by decide,forward,(ordinary (ready a)).2.2.1,
      (route (ready a) a).2.1]
    cases a <;> decide
  simp [p]

/-- Every stored control is the preceding physical joint-zero answer,
qualified by the marker. -/
theorem store :
    stored (row a (i+1))=(marked (row a i) && !run (row a i) 1 9) := by
  rw [control,step,command]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true']
  rw [← State.tag_three,← (report a i).1,← both.signal,marked.iff]
  constructor
  · intro h
    have e := ((both.iff _).mp h).1
    exact ⟨e,(Double.gate e).2.mpr h⟩
  exact fun h => (Double.gate h.1).2.mp h.2

theorem recover : decode (row a i) (edge i)=state a i := by
  simp only [decode,history,show date (edge i)=i by unfold date edge;omega,control]
  split
  · rw [(station a i (by omega) (by omega)).b,(station a i (by omega) (by omega)).c]
  rfl

theorem select : enabled (row a i)=true ↔ (state a i).reg.b=0 := by
  by_cases h : (state a i).reg.tag=0
  · have g : marked (row a i)≠true := fun e =>
      (report a i).2.mp ((marked.iff _).mp e) h
    simp [enabled,g,(State.tag_eq_zero _ |>.mp h).1]
  obtain ⟨e,g⟩ := (report a i).enabled h
  rw [enabled,← State.tag_b,← g,(marked.iff _).mpr e]
  cases u : row a i 9 <;> cases v : row a i 10 <;> simp [flags,u,v]

theorem gate_debit : spendC (row a i) (position i)=debit (state a i).reg := by
  simp only [spendC,debit,select]
  split
  · rename_i hb
    have g := (Double.gate ((report a i).2.mpr
      (fun e => (State.tag_eq_zero _ |>.mp e).1 hb))).2
    rw [both.signal,(report a i).1,State.tag_three,and_iff_right hb] at g
    change Rule30.step (row a i) 9=_
    cases e : Rule30.step (row a i) 9
    · exact (decide_eq_false (fun f => f (g.mp e))).symm
    exact (decide_eq_true (show (state a i).reg.c≠0 from
      fun h => Bool.noConfusion (e.symm.trans (g.mpr h)))).symm
  have b := (Mask.command unmasked (upper (Relay.state true i)) (controller a i)).1
  rw [b,(compared a i).2.1,upper];split <;> rfl

theorem parities : row a i (position i+1)=(state a i).reg.p ∧
    parityC (row a i) (edge i) (state a i).reg.a=(state a i).reg.q := by
  obtain ⟨b,c,_⟩ := Mask.command unmasked (upper (Relay.state true i)) (controller a i)
  obtain ⟨p,h,k,_⟩ := compared a i
  constructor
  · rw [b,h,upper];split <;> rfl
  simp only [parityC,history,show date (edge i)=i by unfold date edge;omega]
  split
  · exact (station _ _ (by omega) (by omega)).parity
  have u : (Relay.state true i).b≠0 := by rw [ne_eq,Relay.active];omega
  rw [upper,if_neg u] at c
  rw [p,c,k (by omega)]

/-- At date 2 the two histories have the same phase and signed
amounts. The stored bit selects opposite directions on B. -/
theorem fork :
    (state a 2).reg=exitState ∧ stored (row a 2)=(!a) ∧
    amountB (row a 3)=(if a then -2 else 0) ∧
    Pair.amount (row a 3)= -1 ∧ Pair.amount (row a 4)=(if a then -1 else -2) := by
  rw [control,(station a 3 (by decide) (by decide)).b,
    (station a 3 (by decide) (by decide)).c,(station a 4 (by decide) (by decide)).c]
  cases a <;> decide

theorem physical :
    run (row a i) 64=row a (i+1) ∧
    (state a (i+1)).reg.a=State.down (state a i).reg.a ∧
    (state a (i+1)).reg.b=(state a i).reg.b-(spendB (row a i) (position i)).toNat
      +2*↑(stored (row a i)).toNat ∧
    (state a (i+1)).reg.c=(state a i).reg.c-(spendC (row a i) (position i)).toNat ∧
    stored (row a (i+1))=(marked (row a i) && !run (row a i) 1 9) := by
  have e := (Mask.command unmasked (upper (Relay.state true i)) (controller a i)).2.2.2.1
  rw [show (upper (Relay.state true i)).a=(Relay.state true i).a by rw [upper];split <;> rfl,
    ← (compared a i).1] at e
  rw [step,spendB,e,gate_debit,control]
  refine ⟨step_row a i,rfl,?_,?_,store a i⟩
  · by_cases h : (state a i).reg.a=0 <;> simp [command,Relay.command,State.next,State.shift,h]
  simp [command,Relay.command,State.shift]

theorem launch_halts (n : Nat) :
    Halts command done ⟨⟨0,30*(n:Int),16*(n:Int)+1+a.toNat⟩,false⟩ ↔ a=false := by
  rw [← early,halts]
  constructor
  · rintro ⟨t,h⟩
    exact ((times a n t).mp h).1
  intro h
  exact ⟨2048*n+192,(times a n _).mpr ⟨h,rfl⟩⟩

end Rule30.Double.Relay.Carry
