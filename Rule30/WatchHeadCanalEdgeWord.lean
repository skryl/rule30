import Rule30.WatchHeadCanalEdge

/-! A six-site detector over the period-thirteen medium.
A single flipped ray can give 000111 at every possible
arrival phase by selecting one of thirteen locations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge

def detector : Detector := ⟨0,[false,false,false,true,true,true],by decide⟩
def Seen (x : Row) (p : Int) := ∀ i : Fin 6, x (p+↑i.val)=decide (3≤i.val)

def source := lay 0 8 23992
def distance (h : Fin 13) : Nat := match h.val with
  | 0 => 28 | 1 => 27 | 2 => 68 | 3 => 14 | 4 => 38
  | 5 => 79 | 6 => 25 | 7 => 10 | 8 => 16 | 9 => 13
  | 10 => 38 | 11 => 30 | _ => 7

theorem matchesAt (x : Row) : detector.fires x ↔ Seen x 0 := by
  have e : ∀ i : Fin 6, detector.pattern.get i=decide (3≤i.val) := by decide +kernel
  exact ⟨fun q i => (q i).trans (e i),fun q i => (q i).trans (e i).symm⟩

theorem range : ∀ h : Fin 13, 5≤distance h ∧ distance h≤79 := by decide +kernel

theorem sourceTop : Fast.Top source 1 23992 := upper 0 8 23992

theorem short (i : Int) (h : 15<i) : source i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [sourceTop]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 23992<2^15)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem safe : Locked source 0 8 := by
  refine ⟨lower _ _ _,1464,by decide,?_⟩
  intro i hi
  rw [Int.zero_add,sourceTop,show 1464=23992%2^11 by decide,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and]

theorem block (t : Nat) : Lower (run source t) 0 (8+t) := by
  induction t with
  | zero => exact safe.1
  | succ t ih =>
    have q : ¬hit (run source t) 0 := by simpa using safe.forever 0 t
    exact ih.next q

private def check (h p : Fin 13) (i : Fin 6) := ground (8+p.val) (distance h-i.val)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem certified : ∀ h p : Fin 13,
    (¬∀ i : Fin 6, check h p i=decide (3≤i.val)) ∧
    ((p.val+distance h)%13=h.val →
      ∀ i : Fin 6, check h p i=decide (i.val=0 ∨ 3≤i.val)) :=
  by decide +kernel

theorem word (h : Fin 13) (t : Nat) :
    ¬Seen (run source t) (-↑(distance h)) ∧
    ((t+distance h)%13=h.val → ∀ i : Fin 6,
      run source t (-↑(distance h)+↑i.val)=decide (i.val=0 ∨ 3≤i.val)) := by
  let p : Fin 13 := ⟨t%13,by omega⟩
  have f (i : Fin 6) :
      run source t (-↑(distance h)+↑i.val)=check h p i := by
    have v := range h
    rw [show -↑(distance h)+↑i.val=(0:Int)-↑(distance h-i.val:Nat) by omega,block]
    simp only [check,p,ground,field,show (8+t%13)%13=(8+t)%13 by omega]
  obtain ⟨e,w⟩ := certified h p
  exact ⟨fun q => e (fun i => (f i).symm.trans (q i)),fun l j =>
    (f j).trans (w (by unfold p;dsimp;omega) j)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
