import Rule30.CounterSpreadResult
import Rule30.TrackOriginRoot

/-!
Two finite inputs, differing only at site three. Neither is any
spatial or temporal translate of the other, even later in the run.
At every higher digit of the single-cell clock this difference leads
to different writes with equal previous targets, infinitely often.
-/
namespace Rule30.CounterSpread
open Counter Clock Carrier Packet

def two (j : Int) := decide (j=0 ∨ j=3)

theorem literal (j : Int) : one j ≠ two j ↔ j=3 := by
  by_cases e : j=3
  · simp [e,one,two]
  simp [one,two,e]

theorem rootTwo : Root two := by
  refine ⟨?_,by decide⟩
  intro i l
  simp [two,show i≠0 by omega,show i≠3 by omega]

theorem distinct (s t : Nat) (d : Int) :
    ¬ TrackOrigin.Match (run one s) (run two t) d := by
  have a : TrackOrigin.Root one := ⟨Center.single,by decide,0,
    fun i l => by simp [one,show i≠0 by omega]⟩
  have b : TrackOrigin.Root two := ⟨⟨rootTwo.high,rootTwo.blank⟩,by decide,3,
    fun i l => by simp [two,show i≠0 by omega, show i≠3 by omega]⟩
  intro h
  exact (literal 3).mpr rfl (congrFun (TrackOrigin.separate a b h).2.2 3)

theorem second : tap 1=8 := by decide +kernel

theorem beginning : Agree 7 (ray one 14) (ray two 14) ∧ ray one 14 8 ≠ ray two 14 8 := by
  have e : ∀ i : Fin 37, (1 <<< 28 : Nat).testBit i = one (-28+i.val) ∧
      (9 <<< 28 : Nat).testBit i = two (-28+i.val) := by decide +kernel
  have r : Has one (-28) 37 (1 <<< 28) := fun i hi => (e ⟨_,hi⟩).1
  have v : Has two (-28) 37 (9 <<< 28) := fun i hi => (e ⟨_,hi⟩).2
  have c : ∀ i : Fin 9, (Packet.evolve (1 <<< 28) 14).testBit i.val =
      (Packet.evolve (9 <<< 28) 14).testBit i.val ↔ i.val<8 := by decide +kernel
  have k (j : Int) (u : 0≤j) (w : j≤8) :
      ray one 14 j=ray two 14 j ↔ j<8 := by
    have f := c ⟨j.toNat,by omega⟩
    dsimp only at f
    rw [r.after (m:=9) 14 (by decide) _ (by omega),
      v.after (m:=9) 14 (by decide) _ (by omega),
      show (-28:Int)+↑(14:Nat)+↑j.toNat=j-↑(14:Nat) by omega] at f
    unfold ray
    rw [f];omega
  refine ⟨?_,fun q => absurd ((k 8 (by decide) (by decide)).mp q) (by decide)⟩
  intro i l
  by_cases h : i<0
  · rw [(root.after 14).blank _ h,(rootTwo.after 14).blank _ h]
  exact (k _ (by omega) (by omega)).mpr (by omega)

theorem opposite : Opposite one two 8 14 := by
  intro t ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => exact beginning.2
  | succ k ih =>
    have z := beginning.1.after k
    rw [←Carrier.add,←Carrier.add] at z
    have g := (clock 1).guard (t:=14+k) (by rw [second];omega)
    rw [second] at g
    change ray one (14+k) (8-1) = false at g
    rw [←Nat.add_assoc,advance,advance,localRule,localRule,←z _ (by omega),
      ←z _ (by omega),g,Bool.false_or,Bool.false_or,ne_eq,Bool.xor_right_inj]
    exact ih (by omega)

theorem every (m t : Nat) (l : 1<m) (u : ready m≤t) :
    ∃ v : Nat, t≤v ∧ v<t+duration 8 (2^m) (tap m) ∧ Change one two (tap m) v := by
  have c := clearance l
  have e := Nat.le_trans (ready_mono (Nat.le_of_lt l)) u
  rw [second] at c
  rw [ready,second] at e
  exact distant opposite c (by omega) u

end Rule30.CounterSpread
