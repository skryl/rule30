import Rule30.CouplerStripeSwitchArrivalVisit

/-! Without any packet the thirteen-cell alphabet is absent
everywhere. The background translates by 561 cells each tick,
a displacement relatively prime to its spatial period. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Plan.Packed (pack)

theorem stepOne (j : Int) : Rule30.run background 1 j=background (j+561) := by
  have a : locate background 0 true=ray background 4 := funext (exterior 0 true)
  have e := travel background 0 true 4 (j+1)
  rw [a,←Carrier.add,show 4+4=1+7 by decide,evolves,Switch.later,←evolves,
    show ray background 1 (j+1)=Rule30.run background 1 j by
      rw [ray,Int.ofNat_one,Int.add_sub_cancel]] at e
  rw [e,←show background (↑(origin 0 true)+(↑(origin 0 true)+(j+1)))=
    ray background 4 (↑(origin 0 true)+(j+1)) from exterior 0 true _,
    show (↑(origin 0 true):Int)=280 by decide,
    show (280:Int)+(280+(j+1))=j+561 by omega]

theorem motion (t : Nat) (j : Int) :
    Rule30.run background t j=background (j+561*↑t) := by
  induction t generalizing j with
  | zero => simp [Rule30.run]
  | succ t ih =>
    have f := stepOne (j+561*↑t)
    rw [Rule30.run,Rule30.step,Rule30.run] at f
    rw [Rule30.run,Rule30.step,ih,ih,ih,
      show j-1+561*↑t=j+561*↑t-1 by omega,show j+1+561*↑t=j+561*↑t+1 by omega,f]
    congr 1
    omega

def appears (x : Row) (t : Nat) (j : Int) :=
  token (pack (fun i => Rule30.run x t (j+↑i)) 13)=true

theorem absentEverywhere (t : Nat) (j : Int) : ¬appears background t j := by
  let s := (421*(j+561*↑t+324)%980).toNat
  have same : pack (fun i => Rule30.run background t (j+↑i)) 13=read background s := by
    apply encode
    intro i _
    rw [motion,motion]
    apply sameBase
    unfold s
    omega
  unfold appears
  rw [same]
  exact absent s

theorem anywhere (a : Program) :
    (∃j t,appears (sheet a) t j) ↔ ∃n,a n≠none := by
  constructor
  · rintro ⟨j,t,z⟩
    apply Classical.byContradiction
    intro b
    have w : ∀n,a n=none := by
      intro n
      exact Classical.byContradiction (fun e => b ⟨n,e⟩)
    rw [empty w] at z
    exact absentEverywhere t j z
  rintro ⟨n,b⟩
  obtain ⟨i,m,d,h⟩ := earliest a b
  exact ⟨-324,date i d,h.alarm.1.1⟩

end Rule30.WriteChain.Switch.Arrival
