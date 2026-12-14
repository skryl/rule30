import Rule30.WatchHeadRefundEdit

/-!
The first freed slot is B itself. A direct light-cone calculation
shows how changing B's release changes A and C at the next read.
The edited scan reaches slot two and tests whether that was the
address originally allocated.
-/
namespace Rule30.HeadRefund
open HeadSlots (State free train readSlot writeSlot hits visits toggle)
open HeadRates (shift)
open HeadContact (Train Stops Clear)
open Packet (Has agree evolve)
open Plan.Packed (join)
open Quad.Hidden (code bank)
open Quad.Glider (after)
open Ruler (frame add)

variable {x : Row} {r n : Nat} {s : State}

theorem secondRay (n : Nat) : (train n).distance 2=9 ∧ (train n).ray 2=24 := by
  let x := (train n).phase 4
  have h := (train n).stop 2 0
  have a := HeadSlots.display n 4
  have c : Clear x 33 9 := by
    intro i l r
    by_cases e : i=27
    · rw [e];exact a.1
    by_cases g : i=26
    · rw [g];exact a.2.2.1
    by_cases d : i=25
    · rw [d];exact a.2.1
    exact (HeadSlots.panel n 4).1.1 i (by omega) r
  have k : Stops x 33 9 := by
    refine (HeadContact.stops_iff (show x 33=true from (train n).pulse 4) (by decide)).2 ⟨c,?_⟩
    exact a.2.2.2
  have z := Stops.unique (by have := ((train n).bounds 2).1;omega) (by decide) h k
  rw [Train.ray,z]
  exact ⟨rfl,rfl⟩

private def header (c : Bool) := join 1 9 c.toNat (code true >>> 33)

private theorem headerAt (g : HeadSlots.Engine x r n s) (l : 1<s.gap) :
    Has (shift x r) 24 193 (header (decide (s.gap=2))) := by
  have d := (g.contact (i:=2) (by omega)).1
  rw [(secondRay n).2,show decide (2=s.gap)=decide (s.gap=2) by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff,eq_comm]] at d
  have q := g.hit
  have a := (HeadContact.stops_iff (show shift x r 33=true from
    g.high 33 (by decide) |>.trans ((HeadSlots.high n 33 (by decide)).symm.trans
      (HeadSlots.begins n))) (by have := ((train n).bounds s.gap).1;omega)).1 q
  have f : Has (shift x r) 24 9 (decide (s.gap=2)).toNat := by
    intro i hi
    by_cases u : i=0
    · rw [u,show (24:Int)+↑(0:Nat)=24 by decide,d]
      cases decide (s.gap=2) <;> decide
    have k : 9≤(train n).distance s.gap := by
      by_cases e : s.gap=2
      · rw [e,(secondRay n).1];omega
      have p := (train n).increasing (i:=2) (j:=s.gap) (by omega)
      rw [(secondRay n).1] at p
      omega
    rw [a.1 _ (by omega) (by omega)]
    exact Nat.testBit_lt_two_pow (by
      have z : 2^1≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      cases decide (s.gap=2) <;> simp <;> omega)
  have b : Has (shift x r) 33 184 (code true >>> 33) := by
    intro i hi
    rw [shift,g.high _ (by omega),bank,show ((33:Int)+↑i)/372=0 by omega,
      show HeadEquity.marks n 0=true by simp [HeadEquity.marks],
      show (((33:Int)+↑i)%372).toNat=33+i by omega,Nat.testBit_shiftRight]
  exact f.append b

private theorem localFlip {c : Bool} (h : Has x 24 193 (header c)) :
    Has (frame x 92) 24 9 (6+(!c).toNat) ∧
    Has (frame (toggle (frame x 4) 26) 88) 24 9 c.toNat := by
  have a := after h 4 (m:=185) (by decide)
  have b : Has (toggle (frame x 4) 26) 24 185 (evolve (header c) 4 ^^^ (1 <<< 2)) := by
    intro i hi
    rw [Nat.testBit_xor,a i hi,Nat.one_shiftLeft,Nat.testBit_two_pow,toggle]
    by_cases e : i=2
    · subst i;simp
    simp [Ne.symm e,show (24:Int)+↑i≠26 by omega]
  exact ⟨(after h 92 (m:=9) (by decide)).replace (Nat.le_refl _) (by cases c <;> decide +kernel),
    (after b 88 (m:=9) (by decide)).replace (Nat.le_refl _) (by cases c <;> decide +kernel)⟩

theorem Machine.contrast (h : Machine x r n s) (e : s.gap=0) (l : 1<free s.slots) :
    let a := shift x r
    let y := frame a 138
    let w := frame (toggle (frame a 50) 26) 88
    let q := decide (free s.slots=2)
    y 25=true ∧ y 26=true ∧ y 24=(!q) ∧
    w 25=false ∧ w 26=false ∧ w 24=q ∧ visits n w 2 ∧ readSlot n w 2=q := by
  have d := (h.valid.issue e).2.2.1
  obtain ⟨p,b⟩ := localFlip (headerAt h.step.row (by omega))
  rw [d,Int.natCast_add,←HeadEquity.cross,←add] at p b
  let y := frame (shift x r) 138
  let w := frame (toggle (frame (shift x r) 50) 26) 88
  let q := decide (free s.slots=2)
  have g : Has y 24 9 (6+(!q).toNat) := p
  have a : Has w 24 9 q.toNat := b
  have k (m : Nat) (hi : m<9) (u : 0<m) : w (24+↑m)=false := by
    rw [←a m hi]
    exact Nat.testBit_lt_two_pow (by
      have z : 2^1≤2^m := Nat.pow_le_pow_right (by decide) u
      cases q <;> simp <;> omega)
  have c : Clear w 33 9 := by
    intro i lo hi
    have v := k (i-24).toNat (by omega) (by omega)
    rwa [show (24:Int)+↑(i-24).toNat=i by omega] at v
  have u : w 33=true := by
    rw [show w=frame (toggle (frame (shift x r) 50) 26) 88 from rfl,
      HeadSlots.above _ _ _ _ (by decide),←add]
    rw [h.row.exactRow]
    have z := (train n).pulse (s.phase+3)
    rw [Train.phase_add] at z
    exact z
  have z : w 24=q := (a 0 (by decide)).symm.trans (by cases q <;> decide)
  refine ⟨(g 1 (by decide)).symm.trans (by cases q <;> decide),
    (g 2 (by decide)).symm.trans (by cases q <;> decide),
    (g 0 (by decide)).symm.trans ?_,k 1 (by decide) (by decide),k 2 (by decide) (by decide),
    z,?_,?_⟩
  · change (6+(!q).toNat).testBit 0=(!q);cases q <;> decide
  · rw [visits,(secondRay n).1]
    exact (HeadContact.reaches_iff u).2 c
  rw [readSlot,(secondRay n).1]
  exact (c.read u (by decide)).trans z

end Rule30.HeadRefund
