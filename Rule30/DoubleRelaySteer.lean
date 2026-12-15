import Rule30.DoubleRelaySteerDetector

/-!
Both signed registers physically move in both directions. The stored
joint test reverses B. When this returns B to zero, the C gate is
enabled and site 19 controls the sign of the unit update.
-/
namespace Rule30.Double.Relay.Steer
open Rotor.Front.Pair.Compass Ruler
open Carry (Config)

def changeC (x : Row) (j : Int) : Int :=
  if spendC x j then (if enabled x && !x 19 then 1 else -1) else 0

def decode (x : Row) (e : Int) : Config :=
  let i := date e
  let q := (state (Pair.history x e) i).reg
  let r := if 0≤i ∧ i≤4 then {q with b:=Carry.amountB x,c:=Pair.amount x} else q
  ⟨r,Carry.stored x⟩

variable (a : Bool) (i : Int)

/-- Every stored control is the preceding physical joint-zero answer,
qualified by the marker. -/
theorem store :
    Carry.stored (row a (i+1))=(marked (row a i) && !run (row a i) 1 9) := by
  rw [control,step,command,offset,Carry.command]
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
    Carry.parityC (row a i) (edge i) (state a i).reg.a=(state a i).reg.q := by
  obtain ⟨b,c,_⟩ := Mask.command unmasked (upper (Relay.state true i)) (controller a i)
  obtain ⟨p,h,k⟩ := compared a i
  constructor
  · rw [b,h,upper];split <;> rfl
  simp only [Carry.parityC,history,show date (edge i)=i by unfold date edge;omega]
  split
  · exact (station _ _ (by omega) (by omega)).parity
  have u : (Relay.state true i).b≠0 := by rw [ne_eq,Relay.active];omega
  rw [upper,if_neg u] at c
  rw [p,c,k (by omega)]

theorem signed :
    (state a (i+1)).reg.c=(state a i).reg.c+changeC (row a i) (position i) := by
  rw [step,command,changeC,gate_debit]
  simp only [offset,Carry.command,State.shift,Relay.command,Int.add_zero,Bool.and_eq_true,
    Bool.not_eq_true',select,debit]
  by_cases b : (state a i).reg.b=0
  · rw [direction _ _ b]
    by_cases p : (state a i).reg.c<0
    · simp [b,p,show ¬0<(state a i).reg.c by omega,show (state a i).reg.c≠0 by omega]
      omega
    by_cases e : (state a i).reg.c=0
    · simp [b,e]
    simp [b,p,e,show 0<(state a i).reg.c by omega]
    omega
  simp [b]
  cases (state a i).reg.p <;> simp <;> omega

/-- Both inputs arrive at the same phase and both signed amounts on
date 2. The stored result then selects increment or decrement on B,
and only the first path increments C back to zero. -/
theorem fork :
    (state a 2).reg=exitState ∧ Carry.stored (row a 2)=(!a) ∧
    Carry.amountB (row a 3)=(if a then -2 else 0) ∧
    Pair.amount (row a 3)= -1 ∧ Pair.amount (row a 4)=(if a then -1 else 0) := by
  rw [control,(station a 3 (by decide) (by decide)).b,
    (station a 3 (by decide) (by decide)).c,(station a 4 (by decide) (by decide)).c]
  cases a <;> decide

theorem physical :
    run (row a i) 64=row a (i+1) ∧
    (state a (i+1)).reg.a=State.down (state a i).reg.a ∧
    (state a (i+1)).reg.b=(state a i).reg.b-(spendB (row a i) (position i)).toNat
      +2*↑(Carry.stored (row a i)).toNat ∧
    (state a (i+1)).reg.c=(state a i).reg.c+changeC (row a i) (position i) ∧
    Carry.stored (row a (i+1))=(marked (row a i) && !run (row a i) 1 9) := by
  have e := (Mask.command unmasked (upper (Relay.state true i)) (controller a i)).2.2.2.1
  rw [show (upper (Relay.state true i)).a=(Relay.state true i).a by rw [upper];split <;> rfl,
    ← (compared a i).1] at e
  refine ⟨step_row a i,?_,?_,signed a i,store a i⟩
  · rw [step];rfl
  rw [step,spendB,e,control]
  by_cases h : (state a i).reg.a=0 <;>
    simp [command,offset,Carry.command,Relay.command,State.next,State.shift,h]

theorem launch_halts (n : Nat) :
    Halts command done ⟨⟨0,30*(n:Int),16*(n:Int)+1+a.toNat⟩,false⟩ ↔ a=false := by
  rw [← early,halts]
  constructor
  · rintro ⟨t,h⟩
    exact ((times a n t).mp h).1
  intro h
  exact ⟨2048*n+256,(times a n _).mpr ⟨h,rfl⟩⟩

end Rule30.Double.Relay.Steer
