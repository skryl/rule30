import Rule30.ClockLatch

/-!
In the region occupied by unread weighted packets and their 40-cell
guard, the receiver's seven-cell strobe is absent. The estimate covers
any complete backward light cone inside the current packet material.
-/
namespace Rule30.ClockLatch
open Packet Plan.Packed CountRail
open Weighted (Op Q cells code width)

private def occurs (n a : Nat) :=
  let v := (a >>> 2) &&& (a >>> 4) &&& (a >>> 6)
  let u := a ||| (a >>> 1) ||| (a >>> 3) ||| (a >>> 5)
  let m := ones (n-6)
  v &&& m &&& (u ^^^ m)

private def clear (n a : Nat) : Nat → Bool
  | 0 => true
  | k+1 => occurs n a == 0 && clear (n-2) (update 1 a) k

private def ending : Fin 3 → Nat
  | 0 => 0x1c407101c4
  | 1 => 0xfc7101c407
  | 2 => guard

private def combined (r : Fin 3) (c : Op) := join 1 40 (ending r) (code c)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem table : ∀ r : Fin 3, ∀ c : Op,
    clear (40+width c) (combined r c) 12=true ∧
    agree 40 (combined r c >>> width c) (ending (Weighted.extend r c))=true := by
  decide +kernel

private theorem base : clear 40 guard 12=true := by decide +kernel

variable {x y : Row} {a n k i r : Nat} {j p : Int} {u : List Op} {c : Op}

private theorem occurs_true (hi : i+7≤n) (m : ∀ k<7, a.testBit (i+k)=(0x54:Nat).testBit k) :
    (occurs n a).testBit i=true := by
  have fst : a.testBit i=false := m 0 (by decide)
  simp only [occurs,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,ones_bit,decide_eq_true (by omega : i<n-6),fst,
    Nat.add_comm 1 i,Nat.add_comm 2 i,Nat.add_comm 3 i,Nat.add_comm 4 i,
    Nat.add_comm 5 i,Nat.add_comm 6 i,
    m 1 (by decide),m 2 (by decide),m 3 (by decide),m 4 (by decide),
    m 5 (by decide),m 6 (by decide)]
  rfl

private theorem clear_ok (v : clear n a k=true) (ht : r<k) :
    occurs (n-2*r) (evolve a r)=0 := by
  induction k generalizing n r a with
  | zero => omega
  | succ k ih =>
    rw [clear,Bool.and_eq_true,beq_iff_eq] at v
    cases r with
    | zero => exact v.1
    | succ r =>
      rw [evolve,show n-2*(r+1)=n-2-2*r by omega]
      exact ih v.2 (by omega)

private theorem no_flag (h : Has x j n a) (cert : clear n a 12=true)
    (hr : r<12) (lo : j≤p-r) (hi : p+6+r<j+n) : ¬Flag (run x r) p := by
  intro hit
  let i := (p-j-r).toNat
  have m := h.after (m:=n-2*r) r (by omega)
  have e := occurs_true (n:=n-2*r) (i:=i) (a:=evolve a r)
    (by unfold i;omega) (by
      intro k hk
      rw [m _ (by unfold i;omega),hit _ hk]
      congr 1
      unfold i
      omega)
  rw [clear_ok cert hr] at e
  simp at e

structure Fabric (x : Row) (j : Int) (u : List Op) : Prop where
  guardBits : Has x (j-↑(cells u)-40) 40 guard
  tape : Channel.Tape x j (u.map token)

private theorem Fabric.split (h : Fabric x j (c::u)) :
    Fabric x (j-↑(width c)) u ∧ Has x (j-↑(width c)) (width c) (code c) := by
  obtain ⟨a,v⟩ := h
  rw [List.map_cons,Channel.Tape] at v
  rw [cells,Int.natCast_add,←Int.sub_sub] at a
  exact ⟨⟨a,v.2⟩,v.1⟩

private theorem Fabric.block (h : Fabric x j (c::u)) (r : Fin 3)
    (e : Has x (j-↑(width c)-40) 40 (ending r)) :
    Has x (j-↑(width c)-40) (40+width c) (combined r c) := by
  exact e.append (b:=code c) (m:=width c)
    (by rw [show j-↑(width c)-40+↑(40:Nat)=j-↑(width c) by omega];exact h.split.2)

private theorem Fabric.last (h : Fabric x j u) :
    ∃ r : Fin 3, Has x (j-40) 40 (ending r) := by
  induction u generalizing j with
  | nil =>
    refine ⟨2,?_⟩
    simpa [cells] using h.guardBits
  | cons c u ih =>
    obtain ⟨r,e⟩ := ih h.split.1
    have m := h.block r e
    have v : Has x (j-40) 40 (combined r c >>> width c) := by
      intro i hi
      rw [Nat.testBit_shiftRight,m _ (by omega)]
      congr 1
      omega
    have hs := (table r c).2
    exact ⟨_,v.replace (by decide) hs⟩

private theorem Fabric.short (h : Fabric x j u) (hr : r<12)
    (lo : j-↑(cells u)-40≤p-r) (hi : p+6+r<j) : ¬Flag (run x r) p := by
  induction u generalizing j with
  | nil =>
    exact no_flag h.guardBits base hr lo (by simp only [cells];omega)
  | cons c u ih =>
    by_cases left : p+6+r<j-↑(width c)
    · rw [cells,Int.natCast_add,←Int.sub_sub] at lo
      exact ih h.split.1 lo left
    obtain ⟨s,v⟩ := h.split.1.last
    exact no_flag (h.block s v) (table s c).1 hr (by omega) (by omega)

private theorem Fabric.steady (h : Fabric x j u) (i : Int)
    (lo : j-↑(cells u)-40≤i) (hi : i<j-24) :
    run x 12 (i+12)=x i := by
  by_cases small : i<j-↑(cells u)-24
  · have v := (h.guardBits.after (m:=16) 12 (by decide)).replace
      (m:=16) (b:=guard) (by decide) (by decide +kernel)
    have e := v (i-(j-↑(cells u)-40)).toNat (by omega)
    rw [h.guardBits _ (by omega),show j-↑(cells u)-40+↑(i-(j-↑(cells u)-40)).toNat=i
      by omega,show j-↑(cells u)-40+↑(12:Nat)+↑(i-(j-↑(cells u)-40)).toNat=i+12 by omega] at e
    exact e.symm
  exact h.tape.safe.2 i (by rw [width_sum];omega) hi

private theorem light (g : ∀ i : Int, p-r≤i → i≤p+r → y (i+12)=x i) :
    run y r (p+12) = run x r p := by
  induction r generalizing p with
  | zero => exact g _ (by omega) (by omega)
  | succ r ih =>
    rw [run,run,step,step,show p+12-1=p-1+12 by omega,show p+12+1=p+1+12 by omega]
    rw [ih (by intros;apply g <;>omega),ih (by intros;apply g <;>omega),
      ih (by intros;apply g <;>omega)]

theorem Fabric.absent (h : Fabric x j u)
    (lo : j-↑(cells u)-40≤p-r) (hi : p+6+r<j) : ¬Flag (run x r) p := by
  induction r using Nat.strongRecOn generalizing p with
  | ind r ih =>
    by_cases lt : r<12
    · exact h.short lt lo hi
    intro hit
    apply ih (r-12) (by omega) (p:=p-12) (by omega) (by omega)
    intro i h₁
    have m := light (r:=r-12) (p:=p-12+i) (x:=x) (y:=run x 12)
      (fun a ha hb => h.steady _ (by omega) (by omega))
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt),
      show p-12+i+12=p+i by omega] at m
    exact (hit i h₁).trans m

end Rule30.ClockLatch
