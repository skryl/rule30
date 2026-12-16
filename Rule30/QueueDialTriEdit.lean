import Rule30.QueueDialTriResult
import Rule30.Locality

/-!
Diagnostic copies only. Replacing any one vote by the opposite
literal at its contact gives the complete alternative contact row.
This also switches the stationary decision whenever the other two
votes disagree. The three-sample test runs across the splice.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Vote (Bits)
open Tower.Sentry.Canal
open Watched.Control.Seven.Edge.Sound
open Port.Vertical (three)

variable (v w : Bits)

private theorem outside (i : Nat) (h : 81≤i) : (code v).testBit i=false := by
  have a : code v<2^81 := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) h))

private theorem asPoll :
    stage v=Poll.change (lay d 11 0x1afb7af72e863e6e22f16) d v.a v.b v.c := by
  have f : ∀i:Fin 81, (code v).testBit i.val =
      ((0x1afb7af72e863e6e22f16:Nat).testBit i.val ^^ (if i.val=23 then v.a
        else if i.val=29 then v.b else if i.val=40 then v.c else false)) := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  funext i
  rw [Poll.change]
  by_cases l : i≤d
  · rw [stage,lay,lay,if_pos l,if_pos l,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),Bool.xor_false]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=d+1+↑k := ⟨(i-d-1).toNat,by omega⟩
  rw [installed,Tower.Sentry.Canal.upper]
  simp only [show d+1+↑k=d+24 ↔ k=23 by omega,show d+1+↑k=d+30 ↔ k=29 by omega,
    show d+1+↑k=d+41 ↔ k=40 by omega]
  by_cases h : k<81
  · exact f ⟨k,h⟩
  have u := outside ⟨false,false,false⟩ k (by omega)
  change (0x1afb7af72e863e6e22f16:Nat).testBit k=false at u
  rw [outside v k (by omega),u,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

private theorem applyTrial (x y : Row) (r : Int) (b : Bool)
    (q : y r=b) (e : ∀i,i≠r → x i=y i) : Tower.trial x r b=y := by
  funext i
  by_cases g : i=r
  · rw [g,Tower.trial,if_pos rfl,q]
  rw [Tower.trial,if_neg g,e i g]

theorem changed (b : Bool) :
    Tower.trial (stage v) (d+24) (!b)=stage {v with a:=b} ∧
    Tower.trial (stage v) (d+30) (!b)=stage {v with b:=b} ∧
    Tower.trial (stage v) (d+41) b=stage {v with c:=b} := by
  have x := bits {v with a:=b}
  have y := bits {v with b:=b}
  have z := bits {v with c:=b}
  simp only [Prod.mk.injEq] at x y z
  refine ⟨applyTrial _ _ _ _ x.1 ?_,applyTrial _ _ _ _ y.2.1 ?_,applyTrial _ _ _ _ z.2.2 ?_⟩
  all_goals intro i h;simp only [asPoll,Poll.change,if_neg h]

def columnAfter (v : Bits) (x : Row) (t : Nat) :=
  if t<date v then run (initial v) t 0 else run x (t-date v) 0

def recorded (v : Bits) (x : Row) :=
  ∃ i,columnAfter v x i=false ∧ columnAfter v x (i+1)=false ∧ columnAfter v x (i+2)=false

private theorem early (i : Nat) (h : i≤date v+1) : ¬three (initial v) i := by
  cases q : v.result with
  | false => exact no v q i
  | true => exact (yes v q).2 i (by unfold alarm pairDate;omega)

private theorem near (i : Nat) (h : i≤date v+1) :
    columnAfter v (stage w) i=run (initial v) i 0 := by
  by_cases l : i<date v
  · rw [columnAfter,if_pos l]
  rw [columnAfter,if_neg l,show i=date v+(i-date v) by omega,run_add,arrive]
  rw [show date v+(i-date v)-date v=i-date v by omega]
  apply light_cone
  intro j _ g
  have e : j≤d := by unfold d count;omega
  rw [stage,stage,lay,lay,if_pos e,if_pos e]

private theorem later (i : Nat) (h : date v≤i) :
    columnAfter v (stage w) i=run (initial w) (date w+(i-date v)) 0 := by
  rw [columnAfter,if_neg (by omega),run_add,arrive]

theorem decision : recorded v (stage w) ↔ w.result=true := by
  constructor
  · rintro ⟨i,x,y,z⟩
    by_cases a : i<date v
    · rw [near v w _ (by omega)] at x y z
      have q : three (initial v) (i+2) :=
        ⟨by omega,by rw [show i+2-2=i by omega,x],by rw [show i+2-1=i+1 by omega,y],z⟩
      exact False.elim (early v _ (by omega) q)
    rw [later v w _ (by omega)] at x y z
    apply (reports w).mp
    exact ⟨date w+(i+2-date v),by omega,
      by rw [show date w+(i+2-date v)-2=date w+(i-date v) by omega,x],
      by rw [show date w+(i+2-date v)-1=date w+(i+1-date v) by omega,y],z⟩
  intro q
  obtain ⟨_,x,y,z⟩ := (yes w q).1
  let t := date v+(alarm w-date w-2)
  have e : alarm w≥date w+2 := by unfold alarm pairDate;omega
  refine ⟨t,?_,?_,?_⟩
  · rw [later v w _ (by unfold t;omega),show date w+(t-date v)=alarm w-2 by unfold t;omega,x]
  · rw [later v w _ (by unfold t;omega),show date w+(t+1-date v)=alarm w-1 by unfold t;omega,y]
  rw [later v w _ (by unfold t;omega),show date w+(t+2-date v)=alarm w by unfold t;omega,z]

theorem effects (b : Bool) :
    let x := run (initial v) (date v)
    (recorded v (Tower.trial x (d+24) (!b)) ↔ Repetition.vote b v.b v.c=true) ∧
    (recorded v (Tower.trial x (d+30) (!b)) ↔ Repetition.vote v.a b v.c=true) ∧
    (recorded v (Tower.trial x (d+41) b) ↔ Repetition.vote v.a v.b b=true) := by
  dsimp only
  obtain ⟨a,g,c⟩ := changed v b
  rw [arrive,a,g,c]
  exact ⟨decision _ _,decision _ _,decision _ _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
