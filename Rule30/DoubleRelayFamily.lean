import Rule30.DoubleRelayFamilyRows

/-!
Two independent natural parameters n and m give phase-zero launches
with B=30n and C=16n+2m. The high part of the station amount can be
recovered from any later C-zero marker. The low part is actually
written by each gate and appears on the next stationary command row.
-/
namespace Rule30.Double.Relay.Family
open Rotor.Front.Pair.Compass Ruler

variable (m : Nat)

theorem joint (z : Int) :
    both.fires (atTick m z) ↔ m=0 ∧ (z=0 ∨ z=64) := by
  rw [both.signal,(track m z).1,value]
  split
  · rename_i h
    by_cases p : z/64=0 ∨ z/64=1
    · rw [at_station m _ p]
      rcases p with e|e <;> rw [e] <;> cases m <;>
        simp [State.tag,bit,initial,middle] <;> omega
    rw [State.tag_three,active]
    omega
  omega

theorem times (n t : Nat) :
    both.fires (run (row m (-32*n)) t) ↔
      m=0 ∧ (t=2048*n ∨ t=2048*n+64) := by
  rw [row,after,joint];omega

theorem joint_now (i : Int) : both.fires (row m i) ↔ done (source m i) := by
  rw [both.signal,(report m i).1,State.tag_three];rfl

theorem select (i : Int) : enabled (row m i)=true ↔ (source m i).b=0 := by
  by_cases h : (source m i).tag=0
  · have g : marked (row m i)≠true := fun e =>
      (report m i).2.mp ((marked.iff _).mp e) h
    simp [enabled,g,(State.tag_eq_zero _ |>.mp h).1]
  obtain ⟨e,g⟩ := (report m i).enabled h
  rw [enabled,← State.tag_b,← g,(marked.iff _).mpr e]
  cases u : row m i 9 <;> cases v : row m i 10 <;> simp [flags,u,v]

theorem gate_debit (i : Int) : spendC (row m i) (position i)=debit (source m i) := by
  simp only [spendC,debit,select]
  split
  · rename_i hb
    have g := (Double.gate ((report m i).2.mpr
      (fun e => (State.tag_eq_zero _ |>.mp e).1 hb))).2
    rw [joint_now,done,and_iff_right hb] at g
    change Rule30.step (row m i) 9=_
    cases e : Rule30.step (row m i) 9
    · exact (decide_eq_false (fun f => f (g.mp e))).symm
    exact (decide_eq_true (show (source m i).c≠0 from
      fun h => Bool.noConfusion (e.symm.trans (g.mpr h)))).symm
  have r := (Mask.command unmasked (upper (source m i)) (controller m i)).1
  rw [r,upper];split <;> rfl

/-- Both stationary gates, including their one-cell comparisons. -/
theorem intervention (r s : Bool) :
    let x := row m 0
    let y := turn x r
    let z := turn y s
    amountAt m x=2*(m:Int) ∧ amountAt m y=amountAt m x-r.toNat ∧
    amountAt m z=amountAt m y-s.toNat ∧ run x 1 9=bit m ∧
    run y 1 9=decide (amountAt m y≠0) ∧
    x 18=false ∧ y 18=r ∧ z 18=(r ^^ s) := by
  rw [row,Int.mul_zero]
  exact control (ready m) _ _

theorem station (i : Int) (h : i=0 ∨ i=1 ∨ i=2) :
    amountAt m (row m i)=(source m i).c ∧ row m i 18=(source m i).q := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := intervention m (bit m) (bit m)
  have y : turn (row m 0) (bit m)=row m 1 := by
    rw [← d,ordinary,step_row];rfl
  rw [y] at b c e g k
  have u : run (row m 1) 1 9=bit m := by
    rw [e,b,a]
    cases m <;> simp [bit] <;> omega
  have z : turn (row m 1) (bit m)=row m 2 := by
    rw [← u,ordinary,step_row];rfl
  rw [z] at c k
  rcases h with rfl|rfl|rfl
  · rw [a,f]
    cases m <;> simp [source,State.shift,State.q,initial,bit,extra] <;> omega
  · rw [b,a,g]
    cases m <;> simp [source,State.shift,State.q,middle,bit,extra] <;> omega
  rw [c,b,a,k]
  cases m <;> simp [source,State.shift,State.q,exitState,bit,extra] <;> omega

theorem parities (i : Int) :
    row m i (position i+1)=(source m i).p ∧
    parityC (row m i) (position i) (source m i).a=(source m i).q := by
  obtain ⟨b,c,_⟩ := Mask.command unmasked (upper (source m i)) (controller m i)
  constructor
  · rw [b,upper];split <;> rfl
  simp only [parityC,select]
  split
  · rename_i hb
    exact (station m i (by rw [active] at hb;omega)).2
  rename_i hb
  rwa [upper,if_neg hb] at c

theorem physical (i : Int) :
    run (row m i) 64=row m (i+1) ∧
    (source m (i+1)).a=State.down (source m i).a ∧
    (source m (i+1)).b=(source m i).b-(spendB (row m i) (position i)).toNat ∧
    (source m (i+1)).c=(source m i).c-(spendC (row m i) (position i)).toNat := by
  have e := (Mask.command unmasked (upper (source m i)) (controller m i)).2.2.2.1
  rw [show (upper (source m i)).a=(source m i).a by rw [upper];split <;> rfl] at e
  rw [step,spendB,e,gate_debit]
  refine ⟨step_row m i,rfl,?_,rfl⟩
  by_cases h : (source m i).a=0 <;> simp [command,State.next,h]

/-- The 98-cell input record is unchanged by the new lower rays. -/
theorem history (i : Int) : branch (suffix (row m i) (edge i)) (date (edge i))=bit m := by
  have g : suffix (row m i) (edge i)=suffix (Relay.row (bit m) i) (edge i) := by
    rw [suffix,suffix,row,Relay.row]
    congr 2
    funext k
    exact shared m _ _ (by unfold edge;omega)
  rw [g,show date (edge i)=i by unfold date edge;omega,Relay.history]

/-- Address e is the absolute rightmost one. Date j is *any* observed
C-zero date from 2 onward. -/
def count (x : Row) (e j : Int) : Nat :=
  if branch (suffix x e) (date e) then 1+(high j).toNat/2 else 0

theorem observed : 2≤signal (row m (endDate m)) := by
  rw [(report m _).1,State.tag_c]
  exact final_zero m

theorem recover_count (i j : Int) (hj : 2≤j) (hit : 2≤signal (row m j)) :
    count (row m i) (edge i) j=m := by
  rw [(report m _).1,State.tag_c] at hit
  rw [count,history,magnitude m j hj hit]
  cases m <;> simp [bit,extra] <;> omega

def decode (x : Row) (e j : Int) :=
  let n := count x e j
  let i := date e
  if 0≤i ∧ i≤2 then {source n i with c:=amountAt n x} else source n i

theorem recover (i j : Int) (hj : 2≤j) (hit : 2≤signal (row m j)) :
    decode (row m i) (edge i) j=source m i := by
  simp only [decode,recover_count m i j hj hit,show date (edge i)=i by unfold date edge;omega]
  split
  · rw [(station m i (by omega)).1]
  rfl

def simulation : Simulation command done both where
  Rel s x := ∃ m i, s=source m i ∧ x=row m i
  finish := by
    rintro _ _ ⟨m,i,rfl,rfl⟩ h
    exact ⟨0,(joint_now m i).mpr h⟩
  advance := by
    rintro _ _ ⟨m,i,rfl,rfl⟩ h
    refine ⟨64,by decide,⟨m,i+1,(step m i).symm,step_row m i⟩,?_⟩
    intro j hj u
    rw [row,after,joint] at u
    apply h
    rw [← joint_now,row,joint]
    omega

theorem halts (i : Int) : Halts command done (source m i) ↔ both.eventually (row m i) :=
  simulation.correct ⟨m,i,rfl,rfl⟩

theorem launch (n : Nat) :
    Halts command done ⟨0,30*(n:Int),16*(n:Int)+2*(m:Int)⟩ ↔ m=0 := by
  rw [← early,halts]
  constructor
  · rintro ⟨t,h⟩
    exact ((times m n t).mp h).1
  intro h
  exact ⟨2048*n,(times m n _).mpr ⟨h,Or.inl rfl⟩⟩

end Rule30.Double.Relay.Family
