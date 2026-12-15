import Rule30.CompassQueueFlareCascadeDockWrite

/-! The input code and both diagnostics at the same absolute
site. The negative branch takes strictly longer to reach this
index. Its time is used only in the initial preparation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
open Pulse (Word)
open CTS (initial next)
open Focus.Path (state elapsed)
open ForwardLoom.Switch.Cascade (program target)
open Prefix (alarm)

private theorem lower (w : Word) : 2^(3*w.length)≤2*Queue.body w+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,Queue.body]
    omega

private theorem orderOf {u v : Word} (l : u.length<v.length) (j : Nat) :
    launch j u<launch j v := by
  have a := lower v
  have d := Queue.bounded u
  have g := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (by omega : 3*u.length+3≤3*v.length)
  rw [Nat.pow_add] at g
  rw [formula,formula]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

variable (u : Word) (b : Bool)

theorem separate (h : 2≤weight u) : ticks u true<ticks u false := by
  have x (a : Bool) :
      launch 0 (input u a)+count u a=launch (3*index u) (output (weight u) a) := by
    have z := (Focus.Path.reaches (path u a h).live).2
    rw [show target.prog=program from rfl,timing u a h,state,(ending u a h).1] at z
    exact z
  have l : (output (weight u) true).length<(output (weight u) false).length := by
    simp [output,length,cycle]
    omega
  have r := orderOf l (3*index u)
  rw [←x,←x] at r
  have e : launch 0 (input u true)=launch 0 (input u false)+16 := by
    simp [formula,input,Queue.body,Bool.toNat]
    omega
  unfold ticks
  omega

theorem packet (h : 2≤weight u) :
    contact u b=Dock.packet (Focus.Path.seed program) (3*index u)
      (Dock.dest target (depth u) (index u)) b := by
  have y := Dock.arrival (p:=target) (path u b h).live (timing u b h)
  rw [size,rate,show target.prog=program from rfl,state,(ending u b h).1] at y
  have g : Dock.flag (output (weight u) b)=b := by rw [Dock.flag,present];cases b <;> rfl
  change contact u b=Dock.packet _ _ _ (Dock.flag (output (weight u) b)) at y
  rw [g] at y
  exact y

theorem sameGeometry {v : Word} (h : 2≤weight u)
    (d : u.length=v.length) (e : weight u=weight v) :
    pin u=pin v ∧ contact u b=contact v b := by
  rw [packet u b h,packet v b (by omega)]
  simp [pin,index,depth,d,e]

theorem pair (h : 2≤weight u) :
    let x := encoding.row (input u false)
    let y := encoding.row (input u true)
    let t := ticks u false
    let s := ticks u true
    s<t ∧ Copy.flip (run x t) (pin u)=run y s ∧
      (∀ j,¬alarm.fires (run x j)) ∧ Flare.first y (s+flight u) ∧
      Flare.first (Copy.flip (run x t) (pin u)) (flight u) ∧
      (∀ j,¬alarm.fires (run (Copy.flip (run y s) (pin u)) j)) := by
  rw [normal u false h,normal u true h]
  exact ⟨separate u h,sameCell u h,quiet u h,firstHit u h,release u h,veto u h⟩

theorem dense (n : Nat) :
    let v := List.replicate (n+2) true
    input v false=cycle (n+2) ∧ input v true=change (n+2) ∧
      index v=markedStep (n+2) ∧ 2≤weight v := by
  have a (m : Nat) : slots (List.replicate m true)=blocks m ∧
      weight (List.replicate m true)=m := by
    induction m with
    | zero => exact ⟨rfl,rfl⟩
    | succ m ih =>
      rw [List.replicate_succ,slots,ih.1,blocks]
      exact ⟨rfl,by simp [weight,List.count_cons,show List.count true
        (List.replicate m true)=m from ih.2]⟩
  dsimp only
  rw [input,input,(a _).1,index,depth,List.length_replicate,(a _).2]
  exact ⟨rfl,rfl,by unfold markedStep;omega,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
