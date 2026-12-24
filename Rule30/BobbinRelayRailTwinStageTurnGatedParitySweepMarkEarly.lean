import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkSafe

/-!
A co-located second cursor can recognize the first change at any marker address by a short fixed prelude and a checkerboard.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- After 16 steps west the short reference has six exceptional groups. -/
def code : Nat → Nat
  | 0 => 12 | 1 => 5 | 2 => 24 | 3 => 26 | 4 => 4 | 5 => 17 | _ => 10

def sight (w : Nat) := 16+w
def shift (t : Nat) : Int := -951-4*↑t

theorem origin (w : Nat) : shift (sight w)=site (sight w) (ray w) := by
  unfold shift sight site ray
  omega

def Base (x : Row) := layer x 0=plate ∧ layer x 28=seed

theorem base {N i j : Nat} (u : i≤N) (v : j≤N) (c : Bool) :
    Base (initial N i j c) := by
  refine ⟨?_,entered u v c (r:=0) (Nat.zero_le _)⟩
  funext q
  simpa only [layer,site,Rule30.run,Int.natCast_zero,Int.zero_sub] using (patch u v c).1 q

theorem prelude {x : Row} (h : Base x) (w i : Nat) (l : i<5) :
    layer x (sight w) (ray w+i)=(code (min w 10)).testBit i := by
  by_cases d : w<12
  · have g : ∀s : Fin 12,∀j : Fin 5,
        (Repeat.manyBits (List.replicate (sight s.val) cold) plateBits).testBit (ray s.val+j.val)=
          (code (min s.val 10)).testBit j.val := by decide +kernel
    have a (q : Nat) (e : q<216) : plate q=plateBits.testBit q := by rw [plate,if_pos e]
    have v := cone x 0 (sight w) (ray w+i) (by unfold sight ray;omega)
    rw [Nat.zero_add,h.1] at v
    rw [v,coldTrace,fillLocalMany a _ _ (by unfold ray;omega),Repeat.many_ok]
    exact g ⟨w,d⟩ ⟨i,l⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 12≤w by omega)
  have t := far paddedSeed (List.replicate s cold)
  rw [List.length_replicate] at t
  rw [show sight (12+s)=28+s by unfold sight;omega,
    cone _ _ _ _ (by unfold ray;omega),h.2,coldTrace,
    t _ (by unfold ray;omega),Bool.false_xor,Nat.min_eq_right (by omega)]
  have a : ∀j : Fin 5,stripe true j.val=(code 10).testBit j.val := by decide +kernel
  rw [←a ⟨i,l⟩]
  unfold stripe ray
  apply decide_eq_decide.mpr
  rw [residue]
  simp
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
