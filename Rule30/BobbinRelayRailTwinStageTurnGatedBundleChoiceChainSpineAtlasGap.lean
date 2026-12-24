import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasWatch

/-! An infinite simulated run has arbitrarily long stretches of unused line positions between successive actual starts. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

variable {m n : Nat}

def actual (x : Row) (G d k : Nat) := ∃n, Visit x G d n (point G d k)
def argument (M : Machine) (i n : Nat) := iterateSource M.next i n

theorem index (g : 0<G) (d : Nat) (b : 0<d)
    (e : point G d i=point G d j) : i=j := by
  have t := congrArg Prod.fst e
  rw [(clock G d i).1,(clock G d j).1] at t
  exact Nat.eq_of_mul_eq_mul_left (rate g b).1 t

theorem continued (h : Room M G) (g : Growing M) (v : 2≤G) (l : ¬Halts M.next M.done i)
    (n : Nat) : ∃p,Visit (rowAt M G i) G M.d n p := by
  induction n with
  | zero => exact ⟨_,Visit.first⟩
  | succ n ih =>
    obtain ⟨p,e⟩ := ih
    obtain ⟨q,_,r⟩ := continuation h g v e (fun t => l ⟨n,t⟩)
    exact ⟨q,r⟩

theorem origins (h : Room M G) (g : Growing M) (v : 2≤G) (l : ¬Halts M.next M.done i) :
    actual (rowAt M G i) G M.d k ↔ ∃n,i+k=argument M i n := by
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨_,b,y⟩ := history h g v e
    have u := index (Balanced.positive h) M.d M.pos y
    exact ⟨n,by unfold argument;omega⟩
  rintro ⟨n,b⟩
  obtain ⟨p,e⟩ := continued h g v l n
  have y := (history h g v e).2.2
  unfold argument at b
  rw [←b,Nat.add_sub_cancel_left] at y
  rw [y] at e
  exact ⟨n,e⟩

theorem gainAt (g : Growing M) (l : ¬Halts M.next M.done i) (n : Nat) :
    argument M i n<argument M i (n+1) ∧
    M.d*argument M i n+argument M i n<M.d*argument M i (n+1) := by
  let a := argument M i n
  have t : ¬M.done a := fun e => l ⟨n,e⟩
  obtain ⟨s,u⟩ := rising g t
  have w := (g a t).2
  have e : argument M i (n+1)=M.next a := extend ..
  rw [e]
  change a<M.next a ∧ M.d*a+a<M.d*M.next a
  omega

theorem grows (g : Growing M) (l : ¬Halts M.next M.done i) (n : Nat) :
    i+n≤argument M i n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := (gainAt g l n).1;omega

theorem monotone (g : Growing M) (l : ¬Halts M.next M.done i) (a : n≤m) :
    argument M i n≤argument M i m := by
  induction a with
  | refl => exact Nat.le_refl _
  | step v ih => exact Nat.le_trans ih (Nat.le_of_lt (gainAt g l _).1)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
