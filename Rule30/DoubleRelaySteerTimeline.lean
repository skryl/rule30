import Rule30.DoubleRelaySteerRows
import Rule30.DoubleRelaySteerSource

/-! All command, marker and parity observations of the signed program. -/
namespace Rule30.Double.Relay.Steer
open Rotor Rotor.Front.Pair.Compass Ruler
open Switch (Strip)

variable (a : Bool)

def value (z : Int) := if z%64=0 then (state a (z/64)).reg.tag else 0

theorem aligned (i : Int) : value a (64*i)=(state a i).reg.tag := by
  rw [value,if_pos (by omega),show 64*i/64=i by omega]

theorem left (i : Int) : Four.Signed.West (row a i) (Borrow.cut (i-4)+64*(i-4)) := by
  rw [row,atTick,show 64*i-256=64*(i-4) by omega]
  exact world.west _ _

theorem controller (i : Int) :
    Strip (row a i) (position i) (port (Relay.state true i)) := by
  intro k
  rw [row,shared a _ _ (by unfold position;omega)]
  exact Carry.controller a i k

theorem rightmost (i : Int) : row a i (edge i)=true ∧ ∀ j>edge i, row a i j=false := by
  rw [row,shared a _ _ (by unfold edge;omega)]
  refine ⟨(Carry.rightmost _ _).1,?_⟩
  intro j hj
  rw [shared a _ _ (by unfold edge at hj;omega)]
  exact (Carry.rightmost _ _).2 j hj

theorem history (i : Int) : Pair.history (row a i) (edge i)=a := by
  have e : Pair.suffix (row a i) (edge i)=Pair.suffix (Carry.row a i) (edge i) := by
    rw [Pair.suffix,Pair.suffix,row,Carry.row]
    congr 2
    funext k
    exact shared a _ _ (by unfold edge;omega)
  have g := Carry.history a i
  unfold Pair.history at g ⊢
  rw [e]
  exact g

theorem track (z : Int) : Report (atTick a z) (value a z) := by
  by_cases p : z≤192
  · have e : marked (atTick a z)=marked (Carry.atTick a z) := by
      rw [marked,marked]
      congr 1
      apply propext
      exact forall_congr' (fun i => by rw [shared a z _ (by omega)])
    have v : value a z=Carry.value a z := by
      rw [value,Carry.value,prior a _ (by omega)]
    rw [v,Report,signal,flags,← marked.iff,e,shared a _ 9 (by omega),shared a _ 10 (by omega)]
    simpa only [Report,signal,flags,marked.iff] using Carry.track a z
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z=193+n := ⟨(z-193).toNat,by omega⟩
  have h : pending (launch (plain a).bit) (plain a)=run (launch a) 192 := by
    rw [(ordinary (ready a)).2.2.2.1]
    cases a <;> rfl
  have g : Pulse.drive (run (launch a) 192) (plain a).gate=run (launch a) 193 := by
    rw [show (plain a).gate=true by cases a <;> rfl,
      ← (ordinary (ready a)).2.2.2.2.1,show 193=192+1 by decide,run_add]
    exact Carry.drive rfl
  have r := response (plain a) n
  rw [h,g,← run_add,← forward,show ↑(193+n:Nat)=(193:Int)+n by omega] at r
  by_cases e : n=63
  · rw [if_pos e] at r
    rw [show 193+(n:Int)=64*4 by omega,aligned,at_four]
    rwa [show 193+(n:Int)=64*4 by omega] at r
  rw [if_neg e] at r
  have q : value a (193+n)=0 := by
    rw [value]
    split
    · have f := future a ((193+n)/64) (by omega)
      rw [State.tag_eq_zero];omega
    rfl
  rw [q];exact r

theorem report (i : Int) : Report (row a i) (state a i).reg.tag := by
  rw [row,← aligned]
  exact track _ _

theorem station (i : Int) (h : 0≤i) (g : i≤4) :
    Carry.Reading (row a i) (state a i).reg := by
  by_cases p : i<4
  · have b := Carry.station a i h g
    have e (j : Int) (hj : 0≤j) : row a i j=Carry.row a i j :=
      shared _ _ _ (by omega)
    refine ⟨?_,?_,?_,report _ _⟩
    · rw [prior _ _ p,Carry.amountB,e 9 (by decide),e 8 (by decide),e 27 (by decide),
        e 17 (by decide),e 75 (by decide)]
      exact b.b
    · rw [prior _ _ p,Pair.amount,e 10 (by decide),e 11 (by decide),e 56 (by decide),
        e 18 (by decide)]
      exact b.c
    rw [prior _ _ p,e 18 (by decide)];exact b.parity
  have k : i=4 := by omega
  subst i
  rw [row,show (64:Int)*4=↑(256:Nat) by decide,forward,(ordinary (ready a)).2.2.2.2.2,at_four]
  cases a
  · exact (measure (t:=.selected false true) (ready false)).2.2.1
  exact (measure (t:=.two) (ready true)).2.2.1

theorem control (i : Int) : Carry.stored (row a i)=(state a i).memory := by
  by_cases p : i<4
  · have g := Carry.control a i
    rw [Carry.stored,(Carry.report a i).1] at g
    rw [Carry.stored,(report a i).1,prior _ _ p,row,shared a _ _ (by omega)]
    exact g
  by_cases f : 5≤i
  · have h := future a i f
    have n : (state a i).memory=false := by
      change (Carry.state a i).memory=false
      rw [← Bool.not_eq_true,Carry.memory];omega
    rw [Carry.stored,(report a i).1,(State.tag_eq_zero _).mpr ⟨by omega,by omega⟩,n]
    rfl
  have k : i=4 := by omega
  subst i
  have e : row a 4 26=false := by
    rw [row,show (64:Int)*4=↑(256:Nat) by decide,forward,(ordinary (ready a)).2.2.2.2.2]
    have r : Strip (launch a) (-256) (input (plain a).bit) := by
      rw [show (plain a).bit=a by cases a <;> rfl]
      exact ready a
    exact ((output_strip (t:=plain a) r) 26).trans (by cases a <;> decide +kernel)
  rw [Carry.stored,e,Bool.and_false,at_four]

theorem select (i : Int) : enabled (row a i)=true ↔ (state a i).reg.b=0 := by
  by_cases h : (state a i).reg.tag=0
  · have g : marked (row a i)≠true := fun e =>
      (report a i).2.mp ((marked.iff _).mp e) h
    simp [enabled,g,(State.tag_eq_zero _ |>.mp h).1]
  obtain ⟨e,g⟩ := (report a i).enabled h
  rw [enabled,← State.tag_b,← g,(marked.iff _).mpr e]
  cases u : row a i 9 <;> cases v : row a i 10 <;> simp [flags,u,v]

/-- Site 19 is the positive direction test whenever B enables the
C station. No assumption about the cell is needed on bypasses. -/
theorem direction (i : Int) (h : (state a i).reg.b=0) :
    row a i 19=decide (0<(state a i).reg.c) := by
  have e : (Carry.state a i).reg.b=0 := by
    simpa [state,offset,State.shift] using h
  have p : i=0 ∨ i=1 ∨ i=3 := by
    by_cases u : i<0
    · have := Carry.past a i u;omega
    by_cases u : 4≤i
    · have := Carry.future a i u;omega
    by_cases u : i=2
    · subst i;cases a <;> contradiction
    omega
  obtain ⟨n,r⟩ : ∃ n : Nat, (64:Int)*i=↑n ∧ n≤192 := ⟨(64*i).toNat,by omega⟩
  rw [row,r.1,forward]
  have f := strip_after (ready a) n (275-n)
  rw [show (-256:Int)+n+↑(275-n:Nat)=19 by omega] at f
  rw [f]
  rcases p with rfl|rfl|rfl
  · rw [show n=0 by omega];cases a <;> decide +kernel
  · rw [show n=64 by omega];cases a <;> decide +kernel
  rw [show n=192 by omega];cases a <;> decide +kernel

end Rule30.Double.Relay.Steer
