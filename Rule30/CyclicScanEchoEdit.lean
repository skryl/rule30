import Rule30.CyclicScanEchoMachine

/-! Flip a generated high letter at its first stationary read.
The next letter is unaffected, while the newly printed output
and the corresponding occupancy on every later pass are suppressed. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter (splice)

def modified (x : Row) (j : Int) (a : Nat) :=
  splice (run x) a (CyclicBank.edit (run x a) (j+↑a))

theorem flip (x : Row) (j : Int) (a t : Nat) (l : a≤t) :
    Rightmost (modified x j a t) (run x t) (j+↑t) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [modified,splice.right,run_add,Int.natCast_add,←Int.add_assoc]
  apply Rightmost.after
  exact ⟨by simp [CyclicBank.edit],fun i h => by rw [CyclicBank.edit,if_neg (by omega)]⟩

theorem untouched (x : Row) (j : Int) (a t : Nat) (i : Int) (g : j+↑t<i) :
    modified x j a t i=run x t i := by
  by_cases l : a≤t
  · exact (flip x j a t l).2 i g
  rw [modified,splice.left (by omega)]

theorem blockSame (x : Row) (j : Int) (a t : Nat) (i : Int) (g : j+3<i) (e : Bool) :
    blockAt e (modified x j a t) (i+↑t)=blockAt e (run x t) (i+↑t) := by
  rw [blockAt,blockAt]
  repeat rw [untouched _ _ _ _ _ (by omega)]

theorem datesSame (x : Row) (j : Int) (a t : Nat) (i : Int) (g : j+↑t+9<i) (e : Bool) :
    (blockDates e (modified x j a) i t).map (observe (modified x j a) i)=
      (blockDates e (run x) i t).map (observe (run x) i) := by
  rw [blockDates,blockDates,untouched _ _ _ _ _ (by omega)]
  split
  · split <;> simp only [List.map_cons,List.map_nil,observe]
    all_goals repeat rw [untouched _ _ _ _ _ (by omega)]
  rfl

variable {x : Row} {h : Int} {s a : Nat} {b : Bool}

theorem Record.off (p : Record (run x) h s (true,b)) (t : Nat)
    (l : a≤t) (m : t≤s) (f : t%17=12) :
    modified x h a t (h+↑t)=false := by
  have e := (flip x h a t l).1
  rw [(p.copy t m f).1] at e
  exact Bool.eq_false_iff.mpr e

theorem Record.cancel (p : Record (run x) h s (true,b)) (t : Nat)
    (l : t+940≤s) (f : t%17=10) (e : Bool) :
    let y := modified x h t
    let i := h+↑t
    run x t i=true ∧ y t i=false ∧ y (t+1) i=true ∧
    blockAt e (run x (t+2)) (i+2)=live e ∧ blockAt e (y (t+2)) (i+2)=[] := by
  have v := p.sent t l f
  dsimp only
  refine ⟨v.1.1,?_,?_,v.output e,?_⟩
  · rw [modified,splice.same,CyclicBank.edit,if_pos rfl,v.1.1];rfl
  · have z : modified x h t (t+1) (h+↑t)=run x (t+1) (h+↑t) := by
      rw [modified,splice.right,run,run,run,step,step,CyclicBank.edit,if_neg (by omega),
        CyclicBank.edit,if_pos rfl,CyclicBank.edit,if_neg (by omega),v.1.2.1]
      simp [localRule]
    exact z.trans v.2.1
  rw [show h+↑t+2=h+↑(t+2) by omega,blockAt,
    p.off (a:=t) (t+2) (by omega) (by omega) (by omega)]
  rfl

end Rule30.CyclicScan.Echo
