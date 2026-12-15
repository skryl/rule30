import Rule30.DoubleRelayFamilyCore

/-!
Append guarded C-zero events to the two live commands. This changes
only the lower rays. The 28-ray port and the bit distinguishing a
zero launch from a positive one remain intact for all signed dates.
-/
namespace Rule30.Double.Relay.Family
open Rotor Rotor.Front.Pair.Compass Ruler
open Switch (Strip)
open Guard (Span)

def chain (x : Nat) (tag : Nat → Fin 4) : Nat → Nat
  | 0 => x
  | n+1 => Guard.slot (chain x tag n) 51 (tag (n+1))

theorem span (x : Nat) (tag : Nat → Fin 4) (n : Nat) :
    Span x (chain x tag n) (64*n) := by
  induction n with
  | zero => simp [Span,chain,power]
  | succ n ih =>
    rw [Nat.mul_succ]
    exact ih.add (Guard.slot_span _ 51 _)

theorem read_chain (x : Nat) (tag : Nat → Fin 4) (n : Nat) {q d : Nat}
    (hd : d<64*n) (h : Span q (chain x tag n) d) :
    Guard.Match q (if d%64=0 then (tag (n-d/64)).val else 0) := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    by_cases p : d<64
    · have e : (if d%64=0 then (tag (n+1-d/64)).val else 0)=
          (if d=0 then (tag (n+1)).val else 0) := by
        by_cases f : d=0
        · simp [f]
        rw [if_neg (by omega),if_neg f]
      rw [e]
      exact Guard.slot_read (x:=chain x tag n) (p:=51) p h
    have e : Span q (chain x tag (n+1)) (d-64+64) := by
      rw [show d-64+64=d by omega]
      exact h
    have u := ih (d:=d-64) (by omega) (e.cut (Guard.slot_span _ 51 _))
    rwa [show (d-64)%64=d%64 by omega,show n-(d-64)/64=n+1-d/64 by omega] at u

variable (m : Nat)

def tags (k : Nat) : Fin 4 := ⟨(source m (2+k)).tag,State.tag_lt_four _⟩
def terminal := chain (power 128 (word m)) (tags m) (wait m)
def atTick (z : Int) := world (terminal m) (z-64*endDate m)
def row (i : Int) := atTick m (64*i)

theorem after (z : Int) (t : Nat) : run (atTick m z) t=atTick m (z+t) := by
  rw [atTick,world.after,atTick,show z-64*endDate m+↑t=z+↑t-64*endDate m by omega]

theorem step_row (i : Int) : run (row m i) 64=row m (i+1) := by
  rw [row,after,row,show 64*i+↑(64:Nat)=64*(i+1) by omega]

theorem forever (i : Int) (n : Nat) : run (row m i) (64*n)=row m (i+n) := by
  rw [row,after,row,show 64*i+↑(64*n:Nat)=64*(i+↑n) by omega]

theorem left (i : Int) : Four.Signed.West (row m i)
    (Borrow.cut (i-endDate m)+64*(i-endDate m)) := by
  rw [row,atTick,show 64*i-64*endDate m=64*(i-endDate m) by omega]
  exact world.west _ _

theorem anchor : atTick m (64*endDate m)=seed (terminal m) := by
  rw [atTick,Int.sub_self,world.zero]

theorem ready : Strip (atTick m 0) (-128) (word m) := by
  obtain ⟨v,h⟩ := world.strip (terminal m) (0-64*endDate m) (-128)
  change Strip (atTick m 0) (-128) v at h
  have e := strip_after h (128+64*wait m)
  rw [after,show (0:Int)+↑(128+64*wait m:Nat)=64*endDate m by unfold endDate;omega,
    anchor,show (-128:Int)+↑(128+64*wait m:Nat)=↑(64*wait m:Nat) by omega] at e
  have g := strip_unique e (seed.shift _ _)
  have d : terminal m >>> (64*wait m)=power (64*wait m) (power 128 (word m)) :=
    (span _ _ _).symm
  rw [d,← power_plus] at g
  rwa [power_inj g] at h

/-- Above the first input ray the complete signed trajectory is
unchanged, even when the later zero events are arbitrarily far away. -/
theorem shared (z : Int) :
    ∀ j≥z, atTick m z j=Relay.atTick (bit m) z j := by
  have u : Strip (atTick m 0) 0 (head (bit m)) := by
    rw [← top]
    exact drop (ready m) 128
  have v : Strip (Relay.atTick (bit m) 0) 0 (head (bit m)) := by
    rw [start]
    exact above _
  intro j hj
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=z+↑k := ⟨(j-z).toNat,by omega⟩
  by_cases p : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=↑n := ⟨z.toNat,by omega⟩
    have e := (strip_after u n k).trans (strip_after v n k).symm
    rwa [after,Relay.after,Int.zero_add] at e
  obtain ⟨a,g⟩ := world.strip (terminal m) (z-64*endDate m) z
  obtain ⟨b,h⟩ := world.strip (last (bit m) (bit m) (bit m)) (z-128) z
  change Strip (atTick m z) z a at g
  change Strip (Relay.atTick (bit m) z) z b at h
  have e := strip_after g (-z).toNat
  have f := strip_after h (-z).toNat
  rw [after,show z+↑(-z).toNat=0 by omega] at e
  rw [Relay.after,show z+↑(-z).toNat=0 by omega] at f
  rw [power_inj ((strip_unique e u).trans (strip_unique f v).symm)] at g
  exact (g k).trans (h k).symm

theorem controller (i : Int) : Strip (row m i) (position i) (port (source m i)) := by
  intro k
  rw [compatible,row,shared m _ _ (by unfold position;omega)]
  exact Relay.controller _ _ _

theorem rightmost (i : Int) : row m i (edge i)=true ∧ ∀ j>edge i, row m i j=false := by
  rw [row,shared m _ _ (by unfold edge;omega)]
  refine ⟨(Relay.rightmost _ _).1,?_⟩
  intro j hj
  rw [shared m _ _ (by unfold edge at hj;omega)]
  exact (Relay.rightmost _ _).2 j hj

private theorem before (z : Int) (hz : z<0) : Report (atTick m z) (value m z) := by
  have v : value m z=0 := by
    rw [value]
    split
    · exact past _ _ (by omega)
    rfl
  rw [v]
  apply Report.absent
  intro hit
  have e : Four.Signed.alarm.fires (Relay.atTick (bit m) z) := by
    rw [Four.Signed.alarm.iff] at hit ⊢
    intro i hi
    rw [← shared m _ _ (by omega)]
    exact hit i hi
  have g := (Relay.track _ _).2.mp e
  rw [Relay.value] at g
  split at g
  · have p := positive (bit m) (z/64) (by omega)
    exact g ((State.tag_eq_zero _).mpr ⟨by omega,by omega⟩)
  exact g rfl

private theorem through (z : Int) (hz : z≤64*endDate m) :
    Report (atTick m z) (value m z) := by
  by_cases p : z<0
  · exact before m z p
  by_cases q : z≤128
  · have e := local_report (ready m) z.toNat (by omega)
    rwa [after,Int.zero_add,Int.toNat_of_nonneg (by omega)] at e
  let d := (64*endDate m-z).toNat
  have de : (d:Int)=64*endDate m-z := by unfold d;omega
  have hd : d<64*wait m := by unfold endDate at de;omega
  rw [atTick,show z-64*endDate m= -↑d by omega]
  obtain ⟨w,h⟩ := world.strip (terminal m) (-↑d) 0
  have a := read_chain (power 128 (word m)) (tags m) _ hd (world.back h)
  apply report_word h
  have e : value m z=(if d%64=0 then (tags m (wait m-d/64)).val else 0) := by
    unfold endDate at de
    rw [value]
    by_cases b : d%64=0
    · rw [if_pos b,if_pos (by omega),tags,show z/64=2+↑(wait m-d/64:Nat) by omega]
    rw [if_neg b,if_neg (by omega)]
  rw [e]
  exact a

theorem track (z : Int) : Report (atTick m z) (value m z) := by
  by_cases p : z≤64*endDate m
  · exact through m z p
  have h := through m (64*endDate m) (Int.le_refl _)
  rw [anchor,aligned] at h
  have e : value m z=0 := by
    rw [value]
    split
    · exact quiet m _ (by omega)
    rfl
  rw [e,atTick,show z-64*endDate m=↑(z-64*endDate m).toNat by omega,world.pos]
  exact Report.absent (seed.silent (h.2.mpr (final_hit m)) (by omega))

theorem report (i : Int) : Report (row m i) (source m i).tag := by
  rw [row,← aligned]
  exact track _ _

end Rule30.Double.Relay.Family
