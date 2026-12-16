import Rule30.QueueVetoFuseTrackHistoryResult
import Rule30.CompassQueueFlareEdge

/-! A reverse-moving interface. Reconstruct a finite prefix using
all four possible eastern inputs. The western continuation is
forced by the synchronizing property of the Flare medium. -/
namespace Rule30.QueueVeto.FuseTrack.Reverse
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short invert invert_ok)
set_option maxRecDepth 8192
set_option Elab.async false

structure Panel where
  p : Int
  n : Nat
  u : Nat
  d : Nat

def Fits (x : Row) (r : Int) (a : Panel) :=
  ∀ i<r+↑a.n,x i=Rim.model a.p a.u (i-r)

def Scar (a : Panel) := 5≤a.n ∧ ¬∀ j : Fin 5,a.u.testBit j.val=bit (a.p+↑j.val)

def Valid (a b : Panel) :=
  0<a.d ∧ a.d≤32 ∧ b.p%143=(a.p-39-↑a.d)%143 ∧ b.n≤a.n+a.d+1 ∧
  ∀ e : Fin 4, invert (word (Rim.model a.p a.u) (-31) (31+a.n)) e.val
      (31+a.n)%2^(32-a.d+b.n)=
    word (Rim.model b.p b.u) (↑a.d-32) (32-a.d+b.n)

instance (a : Panel) : Decidable (Scar a) := by unfold Scar;infer_instance
instance (a b : Panel) : Decidable (Valid a b) := by unfold Valid;infer_instance

variable {a b : Panel} {x : Row} {r : Int}

theorem Fits.base (f : Fits x r a) : Base x r a.p := by
  intro i l
  rw [f i (by omega),Rim.model,if_pos (by omega)]

theorem Fits.previous (f : Fits (step x) r a) (h : Valid a b) :
    Fits x (r-↑a.d) b := by
  obtain ⟨lo,hi,q,s,g⟩ := h
  have t := Back.prior f.base
  have w : word (step x) (r-32+1) (31+a.n)=word (Rim.model a.p a.u) (-31) (31+a.n) := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases m : j<31+a.n
    · rw [word_bit _ _ m,word_bit _ _ m,f _ (by omega)]
      congr 1;omega
    have z := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt m)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) z),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) z)]
  have z := g ⟨word x (r-32+↑(31+a.n:Nat)) 2,short ..⟩
  dsimp only at z
  rw [←w,invert_ok] at z
  intro i l
  by_cases u : i<r-32
  · rw [t _ u,Rim.model,if_pos (by omega)]
    exact same (by omega)
  let j := (i-(r-32)).toNat
  have m : j<32-a.d+b.n := by unfold j;omega
  have v := congrArg (fun y : Nat => y.testBit j) z
  dsimp only at v
  rw [Nat.testBit_mod_two_pow,decide_eq_true m,Bool.true_and,
      word_bit _ _ (by omega),word_bit _ _ m,
      show r-32+↑j=i by unfold j;omega,
      show ↑a.d-32+↑j=i-(r-↑a.d) by unfold j;omega] at v
  exact v

theorem Fits.limit {s p : Int} (f : Fits x r a) (g : Base x s p) (e : Scar a) :
    s≤r+4 := by
  apply Int.le_of_not_gt
  intro l
  obtain ⟨u,v⟩ := e
  apply v
  intro j
  have c := Phase.agree f.base g
  have d := f (r+↑j.val) (by omega)
  rw [g _ (by omega),Rim.model,if_neg (by omega),
    show (r+↑j.val-r).toNat=j.val by omega] at d
  exact d.symm.trans (same (by omega))

end Rule30.QueueVeto.FuseTrack.Reverse
