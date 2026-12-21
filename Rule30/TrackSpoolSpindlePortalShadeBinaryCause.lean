import Rule30.TrackSpoolSpindlePortalShadeBinaryGate

/-!
Diagnostics on the ordinary board. Flip just the generated command
or just the memory at an earlier time. The formulas specify exactly
when each changes the update. All unaltered runs use neither edit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Binary
open Front
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal
variable {x : Tape} {n d j t i k m : Nat} {u v : Trace}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {v₀ : List Op} {a : Bool} {r : Nat}

def edit (x : Row) (z : Int) : Row := fun j=>if j=z then !x j else x j
def altered (v : List Op) (a : Bool) (r k t m : Nat) :=
  Rule30.run (edit (instant v a r t) (site v t (rank k))) (point k m-t)

theorem support (x : Row) (z j : Int) : edit x z j≠x j ↔ j=z := by
  rw [edit]
  split
  · simp_all
  simp_all

theorem trigger (h : Restart.Valid v₀ (0,a)) (u : 0<k) (l : k≤r)
    (b : 2^k*m≤Board.count v₀ a) :
    let x := instant v₀ a r (point k m)
    let z := sign v₀ k m
    Rule30.step (edit x z) (z-1)≠Rule30.step x (z-1) ↔
      rank k%2=0 ∨ m%2=0 := by
  have d := (neighbors h u l b).2.1
  generalize sign v₀ k m=z at *
  generalize instant v₀ a r (point k m)=x at *
  dsimp only
  rw [Rule30.step,Rule30.step,show z-1+1=z by omega,edit,edit,edit,if_neg (by omega),
    if_neg (by omega),if_pos rfl,d,localRule,localRule]
  rw [(by decide : ∀a b c : Bool,(a ^^ (b || !c))≠(a ^^ (b || c)) ↔ b=false)]
  simp only [sideBit,odd,Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem reaches (v : List Op) (a : Bool) (r k m : Nat) (e : t≤point k m) :
    Rightmost (altered v a r k t m) (instant v a r (point k m))
      (site v (point k m) (rank k)) := by
  have p (x : Row) (z : Int) : Rightmost (edit x z) x z :=
    ⟨(support x z z).2 rfl,fun j l=>if_neg (by omega)⟩
  have f := (p (instant v a r t) (site v t (rank k))).after (point k m-t)
  rw [instant,←run_add,show start v+t+(point k m-t)=start v+point k m by omega,
    show site v t (rank k)+↑(point k m-t:Nat)=site v (point k m) (rank k)
      by unfold site;omega] at f
  exact f

theorem stored (h : Restart.Valid v₀ (0,a)) (u : 0<k) (l : k≤r)
    (b : 2^k*m≤Board.count v₀ a) (e : t≤point k m) :
    let i := Board.count v₀ a
    let y := altered v₀ a r k t m
    let z := sign v₀ k m
    y z=terminal k i m ∧ y (z-1)=sideBit k (!odd m) ∧
    advance y z=command k i m (!odd m) := by
  obtain ⟨d,f,_⟩ := neighbors h u l b
  obtain ⟨p,q⟩ := reaches v₀ a r k m e
  have j := (place u).1
  have g := (place u).2.1
  have a' : altered v₀ a r k t m (sign v₀ k m)=terminal k (Board.count v₀ a) m :=
    (q _ (by unfold sign site;omega)).trans d
  have c : altered v₀ a r k t m (sign v₀ k m-1)=sideBit k (!odd m) := by
    by_cases z : rank k%2=1
    · rw [show site v₀ (point k m) (rank k)=sign v₀ k m-1 by
        unfold sign site;unfold index at *;omega,f] at p
      rw [sideBit,decide_eq_true z,Bool.true_and] at p ⊢
      exact (by decide : ∀x y : Bool,x≠y → x= !y) _ _ p
    rw [q _ (by unfold sign site;unfold index at *;omega),f]
    simp [sideBit,z]
  exact ⟨a',c,by rw [advancing,a',c,command]⟩

end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
