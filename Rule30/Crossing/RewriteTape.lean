import Rule30.Crossing.TwoLinks

/-!
The 70-tick clock and 105-ray displacement are exactly five
terminal instructions of the preceding period-2961 tape. An explicit
strip of that background synchronizes inverse evolution through one
whole round for arbitrary commands and data.
-/
namespace Rule30.PhaseReader.Memory.Route.Double
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Banks (ground ring stop)

def tape : List Pair → Row
  | [] => ground
  | (a,b)::ps => (command a b).load (tape ps)

def seed (v : Bool) (ps : List Pair) : Row := fun i =>
  if i < 0 then tape ps i else (Switch.packet false v).testBit i.toNat

theorem supply {x : Row} {ps : List Pair} {a b : Bool}
    (h : Same x (tape ((a,b)::ps)) 0) :
    (command a b).Present x ∧ Same ((command a b).turn x) (tape ps) 0 := by
  obtain ⟨p,q⟩ := Banks.loaded (protectedCommand a b) (tape ps)
  have cmd := Op.Present.other p (y:=x) h
  exact ⟨cmd,fun i hi => (protectedCommand a b cmd h i hi).trans (q i hi)⟩

private def base := Banks.seed false false []
private def sample := join 1 64 (ring >>> 2897) ring
private def cuts : List Nat := [9, 20, 28, 35, 41, 68, 71, 75, 81, 84, 90, 98, 103, 113, 119, 135, 139, 153, 160, 165, 181, 207, 254, 257, 261, 267, 270, 276, 284, 289, 299, 305, 321, 325, 339, 346, 351, 367, 393, 440, 443, 447, 453, 456, 462, 470, 475, 485, 491, 507, 511, 525, 532, 537, 553, 579, 626, 629, 633, 639, 642, 648, 656, 661, 671, 677, 693, 697, 711, 718]

private theorem checked : Sync.test 3025 sample 0 2856 cuts = true := by decide +kernel

private theorem window (n : Nat) : Has base (stop (n+1)) 3025 sample := by
  have h : Has ground (-3167) 3025 sample := by
    have a : Has ground (-3167) 64 (ring >>> 2897) := by
      intro i hi
      rw [Nat.testBit_shiftRight,ground,if_pos (by omega),
        show ((-3167+(i:Int)+142)%2961).toNat=2897+i by omega]
    have b : Has ground (-3103) 2961 ring := by
      intro i hi
      rw [ground,if_pos (by omega),show ((-3103+(i:Int)+142)%2961).toNat=i by omega]
    exact a.append b
  intro i hi
  rw [base,Banks.seed,if_pos (by unfold stop;omega),Banks.tape]
  induction n with
  | zero => exact h i hi
  | succ n ih =>
    rw [show stop (n+1+1)+i=stop (n+1)+i-2961 by unfold stop;omega,
      Banks.periodic _ (by unfold stop;omega)]
    exact ih

private theorem shield {x : Row} {a b : Bool} {n : Nat}
    (h : Same ((command a b).turn x) ground (stop n)) :
    Same x ground (stop (n+1)) := by
  have e : Sync.Strip (Sync.slide base 70) (Sync.slide base 70) (Sync.slide x 70)
      (stop (n+1)) (stop n-105) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    have v := (Banks.ongoing false false [] 5).1 (i+105) (by unfold stop at *;omega)
    rw [List.length_nil,Switch.stage_zero] at v
    change front base 70 (-105+(i+105))=_ at v
    have w := h (i+105) (by omega)
    rw [Connect.turn_eq,atSite] at w
    change front x 70 (-105+(i+105))=_ at w
    rw [show -105+(i+105)=i by omega] at v w
    exact v.trans w.symm
  rw [show stop n-105 = stop (n+1)+↑(2856:Nat) by unfold stop;omega] at e
  have p := Sync.check checked (window n) (x:=base) (y:=x) (l:=stop (n+1)) (by omega) e
  intro i hi
  have q := (p.same i (by omega)).symm
  rw [base,Banks.seed,if_pos (by unfold stop at hi;omega),Banks.tape] at q
  exact q

theorem fixed (ps : List Pair) : Same (tape ps) ground (stop ps.length) := by
  induction ps with
  | nil => exact fun _ _ => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have q := (supply (x:=tape ((a,b)::ps)) (a:=a) (b:=b) (ps:=ps) (fun _ _ => rfl)).2
    exact shield (a:=a) (b:=b) (fun i hi => (q i (by unfold stop at hi;omega)).trans (ih i hi))

theorem fixed_tails (v : Bool) (ps : List Pair) :
    (∀ i : Int, i < stop ps.length →
      seed v ps (i-2961) = seed v ps i ∧ seed v ps i = ground i) ∧
    (∀ i : Int, 5 < i → seed v ps i = false) := by
  refine ⟨?_,?_⟩
  · intro i hi
    have h : i < -142 := by unfold stop at hi;omega
    rw [seed,seed,if_pos (by omega),if_pos (by omega),fixed ps i hi,
      fixed ps (i-2961) (by omega),Banks.periodic i h]
    exact ⟨rfl,rfl⟩
  intro i hi
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show Switch.packet false v < 2^6 by cases v <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.PhaseReader.Memory.Route.Double
