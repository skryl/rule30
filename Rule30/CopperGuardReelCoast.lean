import Rule30.CopperGuardReelSignal

/-! A three-site signal need only transport the second value on
the branch where the first test will miss. Its meaning survives
arbitrarily many blank flight ticks, irrespective of the eastern tail. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)

def Fresh (x : Row) (j : Int) (a b : Bool) :=
  (x (j-2) || x (j-1))=(!b) ∧ (b=true → x j=a)

def Free (x : Row) (j : Int) (a b : Bool) :=
  (∀i<j-2,x i=false) ∧ Fresh x j a b

def Feed (x : Row) (A : Int) (a b : Bool) := Shield x A true ∧ Fresh x (A+10) a b

variable {x : Row} {j l A : Int} {a b : Bool}

theorem loose (g : Dart.Band x l j a b) (w : ∀i<l,x i=false) (r : j-2≤l) (v : l<j) :
    Free x j a b := by
  refine ⟨fun i h => w _ (by omega),?_,fun _ => g.1⟩
  by_cases y : j-2=l
  · rw [y,g.2.1,g.2.2 _ (by omega) (by omega),Bool.or_false]
  rw [w _ (by omega),show j-1=l by omega,g.2.1,Bool.false_or]

theorem coast (g : Free x j a b) (t : Nat) : Free (run x t) (j-↑t) a b := by
  induction t with
  | zero => simpa only [Int.natCast_zero,Int.sub_zero,run] using g
  | succ t ih =>
    obtain ⟨w,v,z⟩ := ih
    rw [run,show j-↑(t+1:Nat)=j-↑t-1 by omega]
    refine ⟨?_,?_,?_⟩
    · intro i u
      rw [Rule30.step,w _ (by omega),w _ (by omega),w _ (by omega)]
      rfl
    · rw [Rule30.step,Rule30.step,w _ (by omega),w _ (by omega),
        show j-↑t-1-1=j-↑t-2 by omega,w (j-↑t-2-1) (by omega),
        show j-↑t-1-2+1=j-↑t-2 by omega,
        show j-↑t-2+1=j-↑t-1 by omega,←v]
      cases h : run x t (j-↑t-2) <;> cases k : run x t (j-↑t-1) <;> rfl
    intro h
    subst b
    simp only [Bool.not_true,Bool.or_eq_false_iff] at v
    rw [Rule30.step,show j-↑t-1-1=j-↑t-2 by omega,Int.sub_add_cancel,v.1,v.2,z rfl]
    simp [localRule]

theorem aligned (g : Feed x A a true) : Ready x A true a true := by
  obtain ⟨q,v,z⟩ := g
  simp only [Bool.not_true,Bool.or_eq_false_iff] at v
  apply prepare q
  rw [show A+↑(delay true)+1=A+10 by change A+↑(9:Nat)+1=A+10;omega]
  refine ⟨z rfl,?_,?_⟩
  · rw [←show A+10-2=A+8 by omega,v.1];rfl
  intro i l r
  rw [show i=A+10-1 by omega,v.2]

def card (r s : Bool) := guide true + (r.toNat <<< 17) + (s.toNat <<< 18)

theorem read (g : Feed x A a b) : run x 9 A=(!b) := by
  let r := x (A+8)
  let s := x (A+9)
  have z : ∀r s : Bool,∀i : Fin 19,(card r s).testBit i.val=
    if i.val<17 then (guide true).testBit i.val else if i.val=17 then r else s :=
    by decide +kernel
  have q : Has x (A-9) 19 (card r s) := by
    intro i l
    rw [z r s ⟨i,l⟩]
    dsimp only
    split
    · rw [g.1 _ (by omega),stock _ _ _ (by change A-↑(9:Nat)≤_;omega),
        show (A-9+↑i-(A-↑(delay true))).toNat=i by
          change (A-9+↑i-(A-↑(9:Nat))).toNat=i;omega]
    split
    · rw [show A-9+↑i=A+8 by omega]
    rw [show A-9+↑i=A+9 by omega]
  have c : ∀r s : Bool,(evolve (card r s) 9).testBit 0=(r||s) := by decide +kernel
  have f := q.after (m:=1) 9 (by decide) 0 (by decide)
  rw [c,show A-9+↑(9:Nat)+↑(0:Nat)=A by omega] at f
  have y := g.2.1
  rw [show A+10-2=A+8 by omega,show A+10-1=A+9 by omega] at y
  exact f.symm.trans y

theorem Feed.head (g : Feed x A a b) : Head (run x 9) A := restored g.1

theorem Feed.samples (g : Feed x A a b) :
    (Coupler.Wicket.Ready (run x (9+8)) (A-7) ∧ run x (9+8) (A-4)=b) ∧
    (b=true → Coupler.Wicket.Ready (run x (9+19)) (A-7) ∧ run x (9+19) (A-4)=a) := by
  have y := sample g.head
  rw [read g,Bool.not_not] at y
  refine ⟨y,?_⟩
  intro u
  subst b
  exact (both (aligned g)).2 rfl

theorem Feed.reports {T : Nat} (g : Feed (run x T) A a b) (f : Fits (T+9) A) :
    let d := due (T+9) A
    (Column.Heartbeat.breaks x d ↔ b=false) ∧
    (Column.Heartbeat.breaks x (d+11) ↔ b=true ∧ a=false) := by
  cases b
  · have h := g.head
    have y := read g
    rw [←run_add] at h y
    have u := (positive f h).mpr y
    refine ⟨iff_of_true u rfl,?_,fun q => by cases q.1⟩
    intro v
    have r := ((Column.Heartbeat.first_miss (armed f (rest h))).mp u).unique
      ((Column.Heartbeat.first_miss (armed f (rest h))).mp v)
    omega
  exact GuardReel.reports (aligned g) f

end Rule30.Copper.GuardReel
