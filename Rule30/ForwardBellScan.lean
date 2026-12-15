import Rule30.ForwardBellRead

/-!
Use the same reading pair for the entire surviving tape. Only the
command slot and an internal copy of that slot are retained. The copy
at the empty contact gives the correct end charge for a single bit.
Include a full extra probe even when the payload already places
that contact at a power of two. This leaves time to read the column
before the first tick with a different timing speed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open Plan (Target)
open Pulse (Word)
open ForwardTandem (Film)
open Duet (slot Slot nextSlot)
open Sync (age)
open Ring.Peak (gap)

inductive Roll (L : Film) : Nat → Position → Position → Prop
  | zero {x} : Roll L 0 x x
  | step {x y z i n} : probe L x y i → Roll L n y z → Roll L (n+1) x z

inductive Scan (L : Film) (z : Nat) : Slot p → Position → Slot p → Position → Prop
  | endOf {a x y} : data L a x=none → Roll L (Duet.extra z+1) x y → Scan L z a x a y
  | step {a x y e r} : data L a x≠none → Read L x y → Scan L z a.next y e r →
      Scan L z a x e r

variable {L : Film} {O n z j : Nat} {x y r : Position} {p : Target} {w : Word}
  {a e c : Slot p}

theorem Roll.unique (f : Roll L n x y) (g : Roll L n x r) : y=r := by
  induction f generalizing r with
  | zero => cases g;rfl
  | step f _ ih =>
    cases g with
    | step h i => obtain rfl := (probe_unique f h).1;exact ih i

theorem Roll.forward (g : Roll L n x y) : now x≤now y := by
  induction g with
  | zero => exact Nat.le_refl _
  | step f _ ih => have h := (moves f).2.2;omega

theorem roll (f : Traces L O) (g : Ready O x) (n : Nat) :
    ∃ y, Roll L n x y ∧ Ready O y ∧ O+y.t=Queue.Half.clock (O+x.t) n := by
  induction n generalizing x with
  | zero => exact ⟨_,.zero,g,rfl⟩
  | succ n ih =>
    obtain ⟨b,h,j,k,_⟩ := hop f g
    obtain ⟨c,i,u,l⟩ := ih j
    rw [Queue.Half.nextClock,Queue.Half.tick]
    rw [k,←Nat.add_assoc] at l
    exact ⟨c,.step h i,u,l⟩

theorem Scan.unique (f : Scan L z a x e y) (g : Scan L z a x c r) : e=c ∧ y=r := by
  induction f generalizing c r with
  | endOf u v =>
    cases g with
    | endOf _ w => exact ⟨rfl,v.unique w⟩
    | step h _ _ => contradiction
  | step h k _ ih =>
    cases g with
    | endOf m _ => contradiction
    | step _ m n => obtain rfl := k.unique m;exact ih n

theorem Scan.time (g : Scan L z a x e y) : now x+32≤now y := by
  induction g with
  | endOf _ w =>
    cases w with
    | step f h => exact Nat.le_trans (moves f).2.2 h.forward
  | step _ v _ ih => have := v.moves.2;omega

theorem Scan.forward (g : Scan L z a x e y) : now x≤now y :=
  Nat.le_trans (Nat.le_add_right _ _) g.time

theorem Scan.before (g : Scan L z a x e y) :
    now x+Trio.wait a.odd x.h+3<now y := by
  have := g.time
  have := Trio.short a.odd x.h
  omega

theorem twice (z k : Nat) : gap (2*Heads.edge z k)=2*Heads.edge z k := by
  rw [Heads.edge,unit,Duet.cap,←Nat.pow_add,Nat.mul_comm 2,←Nat.pow_succ,
    Ring.Peak.Color.dyadic]

theorem scan (f : Traces L O) (g : Ready O x) (d : O+x.t=age p z j w) :
    ∃ y, Scan L z (slot p j) x (slot p (j+w.length)) y ∧ Ready O y ∧
      O+y.t=2*Heads.edge z (j+w.length) := by
  induction w generalizing j x with
  | nil =>
    obtain ⟨y,h,u,k⟩ := roll f g (Duet.extra z+1)
    have m : age p z j []=unit j*(Duet.top z+1) := by
      rw [age,launch,body,Duet.top,Nat.mul_succ (unit j) (terminal z+1)]
    rw [d,m,Queue.Half.clock,Duet.arrive,Queue.Half.tick,←Heads.edge,Heads.power,←Nat.two_mul] at k
    exact ⟨_,.endOf (symbol f d) h,u,k⟩
  | cons b w ih =>
    obtain ⟨y,h,u,k⟩ := pop f g d
    obtain ⟨c,v,a,m⟩ := ih u k
    rw [Sync.endPop]
    refine ⟨_,.step (by rw [symbol f d];simp) h ?_,a,m⟩
    rw [nextSlot]
    exact v

end Rule30.Rotor.Front.Pair.Compass.Bell.Route
